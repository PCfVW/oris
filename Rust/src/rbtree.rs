// SPDX-License-Identifier: MIT OR Apache-2.0
//! Intrusive, augmented red-black tree supporting duplicate keys ("multi-tree").
//!
//! Ports `Cpp/hpha.h`'s `intrusive_multi_rbtree_base`/`intrusive_multi_rbtree<T>` (node
//! layout and multi-tree operations) and the fixup algorithms in `Cpp/hpha.cpp`
//! (`insert_fixup`/`erase_fixup`). This is the tree allocator's free-block index,
//! keyed by block size — the highest-risk module for the cross-port invariant
//! (`ROADMAP.md`), since it counts rotations and coalescing operations, not just final
//! tree shape. Every function below preserves HPHA's operation *order*, not just its
//! net effect, even where a reordering would be mathematically equivalent.
//!
//! # Equal keys: the "chain"
//! HPHA's tree is a *multi*-tree: several elements may share one key (several free
//! blocks of the same size). Rather than allow duplicate tree nodes, exactly one
//! member of an equal-key group occupies a real tree position (the "attached"
//! member); the rest are threaded onto it via `neighbours` — a circular doubly-linked
//! list *distinct* from `list.rs`'s `IntrusiveList` (no separate sentinel: any member
//! can be a valid entry point, and the attached member is simply the one whose
//! `parent` is non-null). This is why [`NodeBase::parent`] is nullable — see
//! `tag.rs`'s `TaggedPtr` doc for why that required revisiting the v0.1.0 Phase 1 design.
//!
//! # Sentinel design
//! Same lazy-self-init pattern as `list.rs`'s `IntrusiveList`, for the same Tree
//! Borrows reason (see that module's doc): the tree's `head` sentinel lives in an
//! `UnsafeCell`, self-links on first touch, and every [`IntrusiveMultiRbTree`] method
//! takes `&self`. The same non-move-after-first-use contract applies.

use crate::tag::{BIT_COLOUR, BIT_SIDE, TaggedPtr};
use core::cell::UnsafeCell;
use core::cmp::Ordering;
use core::marker::PhantomData;
use core::ptr::NonNull;

/// Which of a node's two children/neighbours/tree-order-links a position refers to.
/// Ports `side`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Side {
    Left,
    Right,
}

impl Side {
    /// Array index for this side — a `match`, not an `as` cast (avoids the
    /// `as_conversions` lint entirely rather than annotating around it).
    #[must_use]
    const fn index(self) -> usize {
        match self {
            Side::Left => 0,
            Side::Right => 1,
        }
    }

    /// The other side. Ports `side o = (side)(1 - s)`.
    #[must_use]
    pub(crate) const fn other(self) -> Side {
        match self {
            Side::Left => Side::Right,
            Side::Right => Side::Left,
        }
    }
}

/// How [`IntrusiveMultiRbTree::insert_counted`] placed a node: the `chain`/`node` field
/// of a transition record's `tree+` event (`examples/traces/GRAMMAR.md` §2). The two
/// branches of HPHA's `intrusive_multi_rbtree::do_insert`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum InsertKind {
    /// Linked into the equal-key chain of an existing tree node; the tree's shape is
    /// untouched (`node->link(curNode)`).
    Chain,
    /// Attached as a new tree node and rebalanced (`attach_to` + `insert_fixup`).
    Node,
}

/// How [`IntrusiveMultiRbTree::erase_counted`] removed a node: the `link`/`promote`/`node`
/// field of a transition record's `tree-` event. The three branches of HPHA's
/// `intrusive_multi_rbtree::do_erase`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EraseKind {
    /// A chain member that is not the tree-attached head: unlinked from the chain,
    /// tree untouched.
    Link,
    /// The tree-attached head of a chain: its chain successor takes over its tree
    /// position (`switch_with`), tree shape untouched.
    Promote,
    /// A node with no equal-key duplicates: spliced out of the tree and rebalanced
    /// (`substitute_with` + `erase_fixup`).
    Node,
}

/// A red-black tree node's colour. Ports `colour`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Colour {
    Black,
    Red,
}

/// The embedded fields of a red-black tree node. Ports `node_base`.
///
/// # Invariants
/// - `children[Side::Right] == self` (the "nil" test, [`NodeBase::is_nil`]) marks an
///   empty subtree; every real node's children are themselves live `NodeBase`s or the
///   tree's sentinel.
/// - `neighbours[Side::Left] == self` means this node has no equal-key duplicates
///   ([`NodeBase::chained`] is `false`).
/// - `parent` is null exactly when this node is chained but not its equal-key group's
///   tree-attached representative ([`NodeBase::is_attached`] is `false`) — see the
///   module doc's "Equal keys" section.
#[repr(C)]
#[allow(clippy::exhaustive_structs)]
// EXHAUSTIVE: on-heap ABI mirrored by orisnitsa's extern struct equivalent; frozen.
pub(crate) struct NodeBase {
    /// Left (index 0) and right (index 1) tree children.
    children: [*mut NodeBase; 2],
    /// Left (index 0, "prev") and right (index 1, "next") links in this node's
    /// equal-key group's circular chain.
    neighbours: [*mut NodeBase; 2],
    /// Tagged parent pointer: bit [`BIT_COLOUR`] is this node's red-black colour, bit
    /// [`BIT_SIDE`] is which of the parent's two children this node is. Null (with
    /// either tag state) means this node is a chained, non-tree-attached duplicate.
    parent: TaggedPtr<NodeBase>,
}

const _: () = assert!(size_of::<NodeBase>() == 5 * size_of::<usize>());

impl NodeBase {
    /// A node in the "never linked" state (every link null). Allocator-owned nodes
    /// overlay raw memory and never need this; it exists for nodes that are built by
    /// value and later moved into place (`spomen`'s allocation records), so the stale
    /// links of a moved-from node are never mistaken for live ones.
    pub(crate) const UNLINKED: Self = Self {
        children: [core::ptr::null_mut(); 2],
        neighbours: [core::ptr::null_mut(); 2],
        parent: TaggedPtr::null(),
    };

    // ---- primitive field accessors (one raw dereference each) ----

    /// # Safety
    /// `this` must be live.
    #[must_use]
    // INDEX: `s.index()` is `Side::index`, which only ever returns 0 or 1 — always
    // in bounds for a 2-element array.
    #[allow(clippy::indexing_slicing)]
    unsafe fn raw_child(this: *mut NodeBase, s: Side) -> *mut NodeBase {
        // SAFETY: caller guarantees `this` is live; reads one array element.
        unsafe { (*this).children[s.index()] }
    }

    /// Reads nothing of `this`, which may be a node being created.
    ///
    /// # Safety
    /// `this` must be aligned and valid for writes of a `NodeBase`, whatever bytes it holds.
    // INDEX: `s.index()` is `Side::index`, which only ever returns 0 or 1 — always
    // in bounds for a 2-element array.
    #[allow(clippy::indexing_slicing)]
    unsafe fn raw_set_child(this: *mut NodeBase, s: Side, val: *mut NodeBase) {
        // SAFETY: caller guarantees `this` is valid for writes; writes one array element.
        unsafe { (*this).children[s.index()] = val };
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    // INDEX: `s.index()` is `Side::index`, which only ever returns 0 or 1 — always
    // in bounds for a 2-element array.
    #[allow(clippy::indexing_slicing)]
    unsafe fn raw_neighbour(this: *mut NodeBase, s: Side) -> *mut NodeBase {
        // SAFETY: caller guarantees `this` is live; reads one array element.
        unsafe { (*this).neighbours[s.index()] }
    }

    /// Reads nothing of `this`, which may be a node being created.
    ///
    /// # Safety
    /// `this` must be aligned and valid for writes of a `NodeBase`, whatever bytes it holds.
    // INDEX: `s.index()` is `Side::index`, which only ever returns 0 or 1 — always
    // in bounds for a 2-element array.
    #[allow(clippy::indexing_slicing)]
    unsafe fn raw_set_neighbour(this: *mut NodeBase, s: Side, val: *mut NodeBase) {
        // SAFETY: caller guarantees `this` is valid for writes; writes one array element.
        unsafe { (*this).neighbours[s.index()] = val };
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    unsafe fn raw_parent(this: *mut NodeBase) -> TaggedPtr<NodeBase> {
        // SAFETY: caller guarantees `this` is live; reads one field (Copy).
        unsafe { (*this).parent }
    }

    /// Reads nothing of `this`, which may be a node being created.
    ///
    /// # Safety
    /// `this` must be aligned and valid for writes of a `NodeBase`, whatever bytes it holds.
    unsafe fn raw_set_parent(this: *mut NodeBase, val: TaggedPtr<NodeBase>) {
        // SAFETY: caller guarantees `this` is valid for writes; writes one field.
        unsafe { (*this).parent = val };
    }

    // ---- derived accessors (one primitive call each) ----

    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn child(this: *mut NodeBase, s: Side) -> *mut NodeBase {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_child(this, s) }
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn neighbour(this: *mut NodeBase, s: Side) -> *mut NodeBase {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_neighbour(this, s) }
    }

    /// The node's parent, or null if it is a chained, non-attached duplicate.
    ///
    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn parent(this: *mut NodeBase) -> *mut NodeBase {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_parent(this) }.ptr()
    }

    /// # Safety
    /// `this` must be live and attached ([`NodeBase::is_attached`]).
    #[must_use]
    pub(crate) unsafe fn parent_side(this: *mut NodeBase) -> Side {
        // SAFETY: forwarded from this function's own contract.
        if unsafe { NodeBase::raw_parent(this) }.bit(BIT_SIDE) {
            Side::Right
        } else {
            Side::Left
        }
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn colour(this: *mut NodeBase) -> Colour {
        // SAFETY: forwarded from this function's own contract.
        if unsafe { NodeBase::raw_parent(this) }.bit(BIT_COLOUR) {
            Colour::Red
        } else {
            Colour::Black
        }
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn red(this: *mut NodeBase) -> bool {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::colour(this) == Colour::Red }
    }

    /// This node holds a tree position: it is alone with its key, or the tree-attached
    /// representative of its equal-key group. Ports `node_base::head()` — renamed to avoid
    /// confusion with `list.rs`'s unrelated sentinel-head concept.
    ///
    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn is_attached(this: *mut NodeBase) -> bool {
        // SAFETY: forwarded from this function's own contract.
        !unsafe { NodeBase::parent(this) }.is_null()
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn is_nil(this: *mut NodeBase) -> bool {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_child(this, Side::Right) == this }
    }

    /// This node has equal-key duplicates chained onto it (in either direction; the
    /// chain is circular so both directions are non-self exactly when either is).
    ///
    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn chained(this: *mut NodeBase) -> bool {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_neighbour(this, Side::Left) != this }
    }

    // ---- mutators (compose primitives; one unsafe call per line) ----

    /// Reads nothing of `this`, which may be a node being created.
    ///
    /// # Safety
    /// `this` must be aligned and valid for writes of a `NodeBase`, whatever bytes it holds.
    unsafe fn set_child(this: *mut NodeBase, s: Side, val: *mut NodeBase) {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_set_child(this, s, val) };
    }

    /// Reads nothing of `this`, which may be a node being created.
    ///
    /// # Safety
    /// `this` must be aligned and valid for writes of a `NodeBase`, whatever bytes it holds.
    unsafe fn set_neighbour(this: *mut NodeBase, s: Side, val: *mut NodeBase) {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_set_neighbour(this, s, val) };
    }

    /// Replaces the parent pointer, preserving the current colour/side tag.
    ///
    /// # Safety
    /// `this` must be live.
    unsafe fn set_parent_ptr(this: *mut NodeBase, val: *mut NodeBase) {
        // SAFETY: forwarded from this function's own contract.
        let mut tagged = unsafe { NodeBase::raw_parent(this) };
        tagged.set_ptr(val);
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_set_parent(this, tagged) };
    }

    /// As [`NodeBase::set_parent_ptr`], for a node being created: writes the whole `parent`
    /// word, both tag bits clear, and reads nothing of `this`.
    ///
    /// A deliberate deviation from HPHA (`docs/errata/README.md` E12), whose
    /// `ptr_bits::operator=` keeps the tag bits the word already holds. In a node being
    /// created, that word is still bytes of a free block's payload, possibly uninitialised.
    /// Both callers set both tag bits next, so the node they leave is HPHA's.
    ///
    /// # Safety
    /// `this` must be aligned and valid for writes of a `NodeBase`, whatever bytes it holds.
    unsafe fn init_parent(this: *mut NodeBase, val: *mut NodeBase) {
        // SAFETY: `this` is valid for writes (this function's contract); writes one field.
        unsafe { NodeBase::raw_set_parent(this, TaggedPtr::new(val, 0)) };
    }

    /// # Safety
    /// `this` must be live.
    unsafe fn set_parent_side(this: *mut NodeBase, s: Side) {
        // SAFETY: forwarded from this function's own contract.
        let mut tagged = unsafe { NodeBase::raw_parent(this) };
        match s {
            Side::Left => tagged.clear_bit(BIT_SIDE),
            Side::Right => tagged.set_bit(BIT_SIDE),
        }
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_set_parent(this, tagged) };
    }

    /// # Safety
    /// `this` must be live.
    unsafe fn set_colour(this: *mut NodeBase, c: Colour) {
        // SAFETY: forwarded from this function's own contract.
        let mut tagged = unsafe { NodeBase::raw_parent(this) };
        match c {
            Colour::Black => tagged.clear_bit(BIT_COLOUR),
            Colour::Red => tagged.set_bit(BIT_COLOUR),
        }
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::raw_set_parent(this, tagged) };
    }

    /// # Safety
    /// `this` must be live.
    unsafe fn make_red(this: *mut NodeBase) {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::set_colour(this, Colour::Red) };
    }

    /// # Safety
    /// `this` must be live.
    unsafe fn make_black(this: *mut NodeBase) {
        // SAFETY: forwarded from this function's own contract.
        unsafe { NodeBase::set_colour(this, Colour::Black) };
    }

    // ---- structural operations ----

    /// Rotates `this` down and its side-`o` child (`o` = the side opposite `s`) up
    /// into `this`'s former position. Ports `node_base::rotate`.
    ///
    /// # Safety
    /// `this` must be live and attached, with `this`'s parent's child on `this`'s own
    /// `parent_side` equal to `this` (the standard rotation precondition); `this`'s
    /// side-`o` child must be a live, non-nil node.
    pub(crate) unsafe fn rotate(this: *mut NodeBase, s: Side) {
        #[cfg(test)]
        tests::count_rotation();
        let o = s.other();
        // SAFETY: forwarded from this function's own contract.
        let ps = unsafe { NodeBase::parent_side(this) };
        // SAFETY: forwarded from this function's own contract.
        let this_parent = unsafe { NodeBase::parent(this) };
        // SAFETY: `this_parent` is live (this function's precondition).
        debug_assert!(unsafe { NodeBase::child(this_parent, ps) } == this);
        // SAFETY: forwarded from this function's own contract.
        let top = unsafe { NodeBase::child(this, o) };
        // SAFETY: `top` is live (this function's precondition: a non-nil child).
        let top_s_child = unsafe { NodeBase::child(top, s) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::set_child(this, o, top_s_child) };
        // SAFETY: `top_s_child` is live (read live above, from a live `top`).
        unsafe { NodeBase::set_parent_ptr(top_s_child, this) };
        // SAFETY: same as above.
        unsafe { NodeBase::set_parent_side(top_s_child, o) };
        // SAFETY: `top` is live.
        unsafe { NodeBase::set_parent_ptr(top, this_parent) };
        // SAFETY: `top` is live.
        unsafe { NodeBase::set_parent_side(top, ps) };
        // SAFETY: `this_parent` is live (this function's precondition).
        unsafe { NodeBase::set_child(this_parent, ps, top) };
        // SAFETY: `top` is live.
        unsafe { NodeBase::set_child(top, s, this) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::set_parent_ptr(this, top) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::set_parent_side(this, s) };
    }

    /// The tree-order predecessor (`s` = [`Side::Left`]) or successor (`s` =
    /// [`Side::Right`]) of `this`, walking the equal-key chain first (O(1) for
    /// duplicates) and falling back to a genuine tree walk. Returns the tree's sentinel
    /// after the last node of the walk to the right. Ports `node_base::pred_or_succ`.
    ///
    /// The walk to the left has no such end: from its last node, the climb would go
    /// through the sentinel, whose own side and parent are scratch, and never stop or
    /// return a node that is not a predecessor. HPHA forbids it with an assertion, as here
    /// (`docs/errata/README.md` E14).
    ///
    /// # Safety
    /// `this` must be a live node of a tree. If `s` is [`Side::Left`], it must not be the
    /// last node of the walk to the left: the smallest element if it has no duplicates,
    /// else the one whose left neighbour is its group's tree-attached representative. To the
    /// left, `this` may also be the sentinel of a tree that is not empty: the walk starts there.
    #[must_use]
    pub(crate) unsafe fn pred_or_succ(this: *mut NodeBase, s: Side) -> *mut NodeBase {
        // SAFETY: forwarded from this function's own contract.
        let cur = unsafe { NodeBase::neighbour(this, s) };
        // SAFETY: `cur` is live (a real node's neighbour is always live).
        let cur_parent = unsafe { NodeBase::parent(cur) };
        if cur_parent.is_null() {
            return cur;
        }
        // SAFETY: `cur` is live.
        let first_child = unsafe { NodeBase::child(cur, s) };
        // SAFETY: `first_child` is live (a live node's child is always live, nil or not).
        if unsafe { NodeBase::is_nil(first_child) } {
            // SAFETY: `cur` is live.
            debug_assert!(!unsafe { NodeBase::is_nil(cur) });
            let mut cur = cur;
            let mut xessor = cur_parent;
            // EXPLICIT: climb parents while `cur` is a side-`s` child; `cur`/`xessor`
            // are the state threaded up the tree, not expressible as an iterator.
            loop {
                // SAFETY: `cur` is live.
                if unsafe { NodeBase::parent_side(cur) } != s {
                    break;
                }
                debug_assert!(
                    // SAFETY: `xessor` is live (see below).
                    !unsafe { NodeBase::is_nil(xessor) },
                    "no node comes before the smallest element"
                );
                cur = xessor;
                // SAFETY: `xessor` is live (this loop's own invariant, re-established
                // below on every iteration; true on entry since `cur_parent` is live).
                xessor = unsafe { NodeBase::parent(xessor) };
            }
            xessor
        } else {
            let o = s.other();
            let mut xessor = first_child;
            // EXPLICIT: descend to the subtree's side-`o` extreme; `xessor` is the
            // state threaded down the tree, not expressible as an iterator.
            loop {
                // SAFETY: `xessor` is live.
                let next = unsafe { NodeBase::child(xessor, o) };
                // SAFETY: `next` is live.
                if unsafe { NodeBase::is_nil(next) } {
                    break;
                }
                xessor = next;
            }
            xessor
        }
    }

    /// The extreme node (leftmost for `s` = [`Side::Left`], rightmost for
    /// [`Side::Right`]) of the subtree rooted at `this`. Returns `this` itself if
    /// `this` is nil. Ports `node_base::min_or_max`.
    ///
    /// # Safety
    /// `this` must be live.
    #[must_use]
    // Only reached (in this crate) through `IntrusiveMultiRbTree::minimum`, itself
    // currently exercised only by `block.rs`'s test suite — both are the faithful
    // port of `node_base`/`intrusive_multi_rbtree`'s general-purpose min/max API,
    // kept for completeness rather than because `tree.rs`'s own dispatch needs them.
    #[allow(dead_code)]
    pub(crate) unsafe fn min_or_max(this: *mut NodeBase, s: Side) -> *mut NodeBase {
        let mut cur = this;
        let mut minmax = cur;
        // EXPLICIT: descend to the side-`s` extreme; `cur`/`minmax` are the state
        // threaded down the tree, not expressible as an iterator.
        // SAFETY: `cur` is live (starts live per this function's contract, and is
        // re-established live on every loop iteration below).
        while !unsafe { NodeBase::is_nil(cur) } {
            minmax = cur;
            // SAFETY: `cur` is live (just checked non-nil above).
            cur = unsafe { NodeBase::child(cur, s) };
        }
        minmax
    }

    /// Attaches a freshly-unlinked `this` as `parent`'s side-`s` child (a fresh, red
    /// leaf — rotations/recolouring happen in [`insert_fixup`]). Ports
    /// `node_base::attach_to`.
    ///
    /// # Safety
    /// `this` must be aligned and valid for writes of a `NodeBase`, whatever bytes it holds
    /// (none is read: [`NodeBase::init_parent`]), and not currently part of any tree or chain.
    /// `parent` must be live with a live `child(s)` (nil counts).
    pub(crate) unsafe fn attach_to(this: *mut NodeBase, parent: *mut NodeBase, s: Side) {
        // SAFETY: `this` is valid for writes (this function's contract); writes one field.
        unsafe { NodeBase::set_neighbour(this, Side::Left, this) };
        // SAFETY: `this` is valid for writes; writes one field.
        unsafe { NodeBase::set_neighbour(this, Side::Right, this) };
        // SAFETY: `parent` is live (this function's contract).
        let leaf_child = unsafe { NodeBase::child(parent, s) };
        // SAFETY: `this` is valid for writes; writes one field.
        unsafe { NodeBase::set_child(this, Side::Left, leaf_child) };
        // SAFETY: `this` is valid for writes; writes one field.
        unsafe { NodeBase::set_child(this, Side::Right, leaf_child) };
        // SAFETY: `this` is valid for writes; writes one field.
        unsafe { NodeBase::init_parent(this, parent) };
        // SAFETY: `this` is live: every one of its fields is now written.
        unsafe { NodeBase::set_parent_side(this, s) };
        // SAFETY: `parent` is live.
        unsafe { NodeBase::set_child(parent, s, this) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::make_red(this) };
    }

    /// Splices `child` into `this`'s structural position (parent's child pointer
    /// retargeted; `child`'s own colour is untouched). Used when `this` is being
    /// removed from the tree and has at most one non-nil child. Ports
    /// `node_base::substitute_with`.
    ///
    /// # Safety
    /// `this` must be live and attached. `child` must be live.
    pub(crate) unsafe fn substitute_with(this: *mut NodeBase, child: *mut NodeBase) {
        // SAFETY: forwarded from this function's own contract.
        let ps = unsafe { NodeBase::parent_side(this) };
        // SAFETY: forwarded from this function's own contract.
        let this_parent = unsafe { NodeBase::parent(this) };
        // SAFETY: `child` is live (this function's contract).
        unsafe { NodeBase::set_parent_ptr(child, this_parent) };
        // SAFETY: `child` is live.
        unsafe { NodeBase::set_parent_side(child, ps) };
        // SAFETY: `this_parent` is live (this function's contract: `this` attached).
        unsafe { NodeBase::set_child(this_parent, ps, child) };
    }

    /// Makes `this` assume `node`'s structural position, children, and colour —
    /// `node` is being fully removed from the tree and `this` (its equal-key chain
    /// successor) is taking its place. Ports `node_base::switch_with`.
    ///
    /// # Safety
    /// `this` must be live, and `this != node`. `node` must be live and attached. `node`'s
    /// children and parent must be live.
    pub(crate) unsafe fn switch_with(this: *mut NodeBase, node: *mut NodeBase) {
        debug_assert!(this != node);
        // SAFETY: forwarded from this function's own contract.
        debug_assert!(unsafe { NodeBase::is_attached(node) });
        // SAFETY: forwarded from this function's own contract.
        let nps = unsafe { NodeBase::parent_side(node) };
        // SAFETY: `node` is live (this function's contract).
        let node_left = unsafe { NodeBase::child(node, Side::Left) };
        // SAFETY: `node` is live.
        let node_right = unsafe { NodeBase::child(node, Side::Right) };
        // SAFETY: `this` must be live (a node about to replace another is always live).
        unsafe { NodeBase::set_child(this, Side::Left, node_left) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::set_child(this, Side::Right, node_right) };
        // SAFETY: forwarded from this function's own contract.
        let node_parent = unsafe { NodeBase::parent(node) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::set_parent_ptr(this, node_parent) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::set_parent_side(this, nps) };
        // SAFETY: `node_left` is live (this function's contract).
        unsafe { NodeBase::set_parent_ptr(node_left, this) };
        // SAFETY: `node_left` is live.
        unsafe { NodeBase::set_parent_side(node_left, Side::Left) };
        // SAFETY: `node_right` is live (this function's contract).
        unsafe { NodeBase::set_parent_ptr(node_right, this) };
        // SAFETY: `node_right` is live.
        unsafe { NodeBase::set_parent_side(node_right, Side::Right) };
        // SAFETY: `node_parent` is live (this function's contract).
        unsafe { NodeBase::set_child(node_parent, nps, this) };
        // SAFETY: `node` is live.
        let node_colour = unsafe { NodeBase::colour(node) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::set_colour(this, node_colour) };
    }

    /// Removes `this` from its equal-key group's chain. Ports `node_base::unlink`
    /// (the chain-unlink overload — distinct from the tree-structural removal in
    /// [`IntrusiveMultiRbTree::erase`]).
    ///
    /// # Safety
    /// `this` must be live and currently chained ([`NodeBase::chained`]) or
    /// self-linked (a no-op splice in that case).
    pub(crate) unsafe fn unlink_from_chain(this: *mut NodeBase) {
        // SAFETY: `this` is live (this function's contract); reads one field.
        let next = unsafe { NodeBase::raw_neighbour(this, Side::Right) };
        // SAFETY: `this` is live; reads one field.
        let prev = unsafe { NodeBase::raw_neighbour(this, Side::Left) };
        // SAFETY: `next` is live (a live node's neighbour is always live).
        unsafe { NodeBase::set_neighbour(next, Side::Left, prev) };
        // SAFETY: `prev` is live.
        unsafe { NodeBase::set_neighbour(prev, Side::Right, next) };
    }

    /// Chains `this` into `node`'s equal-key group, immediately before `node`.
    /// `this` becomes a plain chain link: no tree position, no colour that matters,
    /// null parent. Ports `node_base::link`.
    ///
    /// # Safety
    /// `this` must be aligned and valid for writes of a `NodeBase`, whatever bytes it holds
    /// (none is read: [`NodeBase::init_parent`]), and not currently part of any tree or chain.
    /// `node` must be live.
    pub(crate) unsafe fn link_into_chain(this: *mut NodeBase, node: *mut NodeBase) {
        // SAFETY: `node` is live (this function's contract); reads one field.
        let node_prev = unsafe { NodeBase::raw_neighbour(node, Side::Left) };
        // SAFETY: `this` is valid for writes (this function's contract); writes one field.
        unsafe { NodeBase::set_neighbour(this, Side::Left, node_prev) };
        // SAFETY: `this` is valid for writes; writes one field.
        unsafe { NodeBase::set_neighbour(this, Side::Right, node) };
        // SAFETY: `node` is live.
        unsafe { NodeBase::set_neighbour(node, Side::Left, this) };
        // SAFETY: `node_prev` is live (a live node's neighbour is always live).
        unsafe { NodeBase::set_neighbour(node_prev, Side::Right, this) };
        // SAFETY: `this` is valid for writes; writes one field.
        unsafe { NodeBase::set_child(this, Side::Left, core::ptr::null_mut()) };
        // SAFETY: `this` is valid for writes; writes one field.
        unsafe { NodeBase::set_child(this, Side::Right, core::ptr::null_mut()) };
        // SAFETY: `this` is valid for writes; writes one field.
        unsafe { NodeBase::init_parent(this, core::ptr::null_mut()) };
        // SAFETY: `this` is live: every one of its fields is now written.
        unsafe { NodeBase::set_parent_side(this, Side::Left) };
        // SAFETY: `this` is live.
        unsafe { NodeBase::make_red(this) };
    }
}

/// Rebalances after [`NodeBase::attach_to`] attached `node` as a fresh red leaf, and
/// returns the number of rotations it performed (at most two). Ports
/// `intrusive_multi_rbtree_base::insert_fixup` (`Cpp/hpha.cpp`); the count is this
/// port's addition, for the transition record's `rot=` field.
///
/// # Safety
/// `head` must be a live tree sentinel; `node` must be a live, just-attached node.
unsafe fn insert_fixup(head: *mut NodeBase, node: *mut NodeBase) -> u32 {
    let mut rotations = 0;
    let mut cur = node;
    // SAFETY: `cur` is live (this function's contract).
    let mut p = unsafe { NodeBase::parent(cur) };
    // EXPLICIT: climb and recolour/rotate while the parent is red; `cur`/`p` are the
    // state threaded up the tree, not expressible as an iterator.
    // SAFETY: `p` is live (re-established live at the bottom of every loop iteration;
    // true on entry since a freshly-attached node always has a live parent).
    while unsafe { NodeBase::red(p) } {
        // SAFETY: `p` is live (just read as red above).
        let pp = unsafe { NodeBase::parent(p) };
        debug_assert!(pp != head);
        // SAFETY: `p` is live.
        let s = unsafe { NodeBase::parent_side(p) };
        let o = s.other();
        // SAFETY: `pp` is live (a red node is never the tree's own root sentinel
        // child, so it always has a live parent).
        let pp_right = unsafe { NodeBase::child(pp, o) };
        // SAFETY: `pp_right` is live.
        if unsafe { NodeBase::red(pp_right) } {
            // SAFETY: `p` is live.
            unsafe { NodeBase::make_black(p) };
            // SAFETY: `pp_right` is live.
            unsafe { NodeBase::make_black(pp_right) };
            // SAFETY: `pp` is live.
            unsafe { NodeBase::make_red(pp) };
            cur = pp;
            // SAFETY: `cur` is live.
            p = unsafe { NodeBase::parent(cur) };
        } else {
            // SAFETY: `p` is live.
            let p_o_child = unsafe { NodeBase::child(p, o) };
            if cur == p_o_child {
                cur = p;
                // SAFETY: `cur` is live.
                unsafe { NodeBase::rotate(cur, s) };
                rotations += 1;
                // SAFETY: `cur` is live.
                p = unsafe { NodeBase::parent(cur) };
            }
            // SAFETY: `p` is live.
            unsafe { NodeBase::make_black(p) };
            // SAFETY: `pp` is live.
            unsafe { NodeBase::make_red(pp) };
            // SAFETY: `pp` is live.
            unsafe { NodeBase::rotate(pp, o) };
            rotations += 1;
        }
    }
    // SAFETY: `head` is live (this function's contract).
    let root = unsafe { NodeBase::child(head, Side::Left) };
    // SAFETY: `root` is live (the tree's root is always live, nil or not).
    unsafe { NodeBase::make_black(root) };
    rotations
}

/// Rebalances after a black node was spliced out during erase, starting from the
/// child (`node`) that took its place (possibly the tree's own nil sentinel — that is
/// exactly the "double black at an empty subtree" case this walk terminates from via
/// the `cur != root` / `cur` red checks, as in HPHA, except that `root` is read once, on
/// entry, where HPHA re-reads it: `Lean/docs/heap-layer.md` §6), and returns the number
/// of rotations it performed (at most three). Ports
/// `intrusive_multi_rbtree_base::erase_fixup` (`Cpp/hpha.cpp`); the count is this port's
/// addition, for the transition record's `rot=` field.
///
/// # Safety
/// `head` must be a live tree sentinel; `node` must be live.
// `p`/`s`/`o`/`w`/`c` deliberately mirror `Cpp/hpha.cpp`'s own variable names
// (`p`, `s`, `o`, `w`, `c`) line-for-line, so this algorithm can be audited side by
// side against the reference it ports — renaming them to longer names would work
// against exactly the review that matters most for this function. `w_o_child`/
// `w_s_child` are deliberately parallel names for symmetric concepts (`w`'s child on
// side `o` vs. side `s`), not a naming mistake.
#[allow(clippy::many_single_char_names, clippy::similar_names)]
unsafe fn erase_fixup(head: *mut NodeBase, node: *mut NodeBase) -> u32 {
    let mut rotations = 0;
    let mut cur = node;
    // SAFETY: `head` is live (this function's contract).
    let root = unsafe { NodeBase::child(head, Side::Left) };
    // EXPLICIT: climb and rebalance while `cur` is black and not the root; `cur` is
    // the state threaded up the tree, not expressible as an iterator.
    // SAFETY: `cur` is live (this function's contract, re-established at the bottom
    // of every loop iteration below).
    while !unsafe { NodeBase::red(cur) } && cur != root {
        // SAFETY: `cur` is live.
        let p = unsafe { NodeBase::parent(cur) };
        // SAFETY: `cur` is live.
        let s = unsafe { NodeBase::parent_side(cur) };
        let o = s.other();
        // SAFETY: `p` is live.
        let mut w = unsafe { NodeBase::child(p, o) };
        debug_assert!(w != head);
        // SAFETY: `w` is live.
        if unsafe { NodeBase::red(w) } {
            debug_assert!({
                // SAFETY: `w` is live.
                let left = unsafe { NodeBase::child(w, Side::Left) };
                // SAFETY: `left` is live (a live node's child is always live, nil or not).
                !unsafe { NodeBase::red(left) }
            });
            debug_assert!({
                // SAFETY: `w` is live.
                let right = unsafe { NodeBase::child(w, Side::Right) };
                // SAFETY: `right` is live (a live node's child is always live, nil or not).
                !unsafe { NodeBase::red(right) }
            });
            // SAFETY: `w` is live.
            unsafe { NodeBase::make_black(w) };
            // SAFETY: `p` is live.
            unsafe { NodeBase::make_red(p) };
            // SAFETY: `w` is live.
            w = unsafe { NodeBase::child(w, s) };
            // SAFETY: `p` is live.
            unsafe { NodeBase::rotate(p, s) };
            rotations += 1;
        }
        debug_assert!(w != head);
        // SAFETY: `w` is live.
        let w_left = unsafe { NodeBase::child(w, Side::Left) };
        // SAFETY: `w` is live.
        let w_right = unsafe { NodeBase::child(w, Side::Right) };
        // SAFETY: `w_left` is live.
        let w_left_black = unsafe { !NodeBase::red(w_left) };
        // SAFETY: `w_right` is live.
        let w_right_black = unsafe { !NodeBase::red(w_right) };
        if w_left_black && w_right_black {
            // SAFETY: `w` is live.
            unsafe { NodeBase::make_red(w) };
            cur = p;
        } else {
            // SAFETY: `w` is live.
            let w_o_child = unsafe { NodeBase::child(w, o) };
            // SAFETY: `w_o_child` is live.
            if unsafe { !NodeBase::red(w_o_child) } {
                // SAFETY: `w` is live.
                let w_s_child = unsafe { NodeBase::child(w, s) };
                // SAFETY: `w_s_child` is live.
                unsafe { NodeBase::make_black(w_s_child) };
                // SAFETY: `w` is live.
                unsafe { NodeBase::make_red(w) };
                let c = w_s_child;
                // SAFETY: `w` is live.
                unsafe { NodeBase::rotate(w, o) };
                rotations += 1;
                w = c;
                debug_assert!(w != head);
            }
            debug_assert!({
                // SAFETY: `w` is live.
                let far = unsafe { NodeBase::child(w, o) };
                // SAFETY: `far` is live (a live node's child is always live, nil or not).
                unsafe { NodeBase::red(far) }
            });
            // SAFETY: `p` is live.
            let p_colour = unsafe { NodeBase::colour(p) };
            // SAFETY: `w` is live.
            unsafe { NodeBase::set_colour(w, p_colour) };
            // SAFETY: `p` is live.
            unsafe { NodeBase::make_black(p) };
            // SAFETY: `w` is live.
            let w_o_child = unsafe { NodeBase::child(w, o) };
            // SAFETY: `w_o_child` is live.
            unsafe { NodeBase::make_black(w_o_child) };
            // SAFETY: `p` is live.
            unsafe { NodeBase::rotate(p, s) };
            rotations += 1;
            cur = root;
        }
    }
    // SAFETY: `cur` is live.
    unsafe { NodeBase::make_black(cur) };
    rotations
}

/// Marks `Self` as usable as an [`IntrusiveMultiRbTree`] element.
///
/// # Safety
/// Implementors must place a [`NodeBase`] at byte offset 0 of `Self` (e.g. as the
/// first field of a `#[repr(C)]` struct), so that a `NonNull<Self>` and the
/// `NonNull<NodeBase>` obtained from [`RbNode::node`] denote the same address and are
/// interchangeable via `.cast()`.
pub(crate) unsafe trait RbNode: Sized {
    /// The query key type for [`IntrusiveMultiRbTree::lower_bound`]/`upper_bound`.
    type Key: ?Sized;

    /// This node's embedded [`NodeBase`].
    #[must_use]
    fn node(this: NonNull<Self>) -> NonNull<NodeBase> {
        this.cast()
    }

    /// Recovers the owning node from one of its [`NodeBase`]'s pointers.
    #[must_use]
    fn from_node(node: NonNull<NodeBase>) -> NonNull<Self> {
        node.cast()
    }

    /// Orders `this` against `other`. Ports the element type's `operator<`/`operator>`
    /// pair — `Ordering::Equal` here is HPHA's `!(a<b) && !(a>b)`, its definition of
    /// "same key, chain together" (a strict weak ordering's equivalence, not identity).
    ///
    /// # Safety
    /// `this` and `other` must both be live, except that `this`'s [`NodeBase`] may not be
    /// initialised yet: [`IntrusiveMultiRbTree::insert`] compares a node before writing it.
    /// An implementation must not read it, nor make a reference that covers it.
    unsafe fn cmp(this: NonNull<Self>, other: NonNull<Self>) -> Ordering;

    /// Orders `this` against a query `key`. Ports the element type's `operator<
    /// (const K&)`/`operator>(const K&)` pair used by `lower_bound`/`upper_bound`.
    ///
    /// # Safety
    /// `this` must be live.
    unsafe fn cmp_key(this: NonNull<Self>, key: &Self::Key) -> Ordering;
}

/// An intrusive multi-tree of `T`, headed by a self-referential sentinel. Ports
/// `intrusive_multi_rbtree<T>`. See the module doc for the lazy-sentinel-init and
/// non-move-after-first-use contract every method here relies on (identical in spirit
/// to `list.rs`'s `IntrusiveList`).
pub(crate) struct IntrusiveMultiRbTree<T: RbNode> {
    head: UnsafeCell<NodeBase>,
    _marker: PhantomData<T>,
}

impl<T: RbNode> IntrusiveMultiRbTree<T> {
    /// Builds an empty tree. The sentinel is **not** self-linked yet — see the module
    /// doc.
    pub(crate) const fn new() -> Self {
        Self {
            head: UnsafeCell::new(NodeBase::UNLINKED),
            _marker: PhantomData,
        }
    }

    /// Returns a raw pointer to this tree's own head sentinel, self-linking it (all
    /// three link groups, to itself) on the first call. Same `UnsafeCell` rationale as
    /// `list.rs`'s `IntrusiveList::head_ptr`.
    fn head_ptr(&self) -> *mut NodeBase {
        let head = self.head.get();
        // SAFETY: `head` is live (the cell's own allocation).
        let right_child = unsafe { NodeBase::raw_child(head, Side::Right) };
        if right_child.is_null() {
            // First touch since `new()` — self-link the sentinel now that its final
            // address is known; `new()` itself cannot do this (module doc).
            // SAFETY: `head` is live.
            unsafe { NodeBase::set_child(head, Side::Left, head) };
            // SAFETY: `head` is live.
            unsafe { NodeBase::set_child(head, Side::Right, head) };
            // SAFETY: `head` is live.
            unsafe { NodeBase::set_neighbour(head, Side::Left, head) };
            // SAFETY: `head` is live.
            unsafe { NodeBase::set_neighbour(head, Side::Right, head) };
            // SAFETY: `head` is live.
            unsafe { NodeBase::raw_set_parent(head, TaggedPtr::new(head, 0)) };
        }
        head
    }

    /// Whether this tree currently holds no nodes. Ports
    /// `intrusive_multi_rbtree::empty`.
    #[must_use]
    // General-purpose API completeness; `tree.rs` never needs to ask an
    // `IntrusiveMultiRbTree` directly whether it is empty (a `lower_bound`/`succ`
    // returning `None` already tells every caller what it needs).
    #[allow(dead_code)]
    pub(crate) fn is_empty(&self) -> bool {
        let head = self.head_ptr();
        // SAFETY: `head_ptr` always returns a live, at-least-self-linked sentinel.
        unsafe { NodeBase::child(head, Side::Left) == head }
    }

    #[must_use]
    fn root(&self) -> *mut NodeBase {
        let head = self.head_ptr();
        // SAFETY: `head` is live and linked.
        unsafe { NodeBase::child(head, Side::Left) }
    }

    /// Inserts `node`. If an equal-key element already exists, `node` is chained onto
    /// it instead of becoming a new tree position. Ports `intrusive_multi_rbtree::
    /// do_insert`.
    // The tree allocator calls the counted form; the uncounted one serves the debug record
    // store and the tests, so a plain build has no caller.
    #[cfg_attr(not(feature = "debug-allocator"), allow(dead_code))]
    pub(crate) fn insert(&self, node: NonNull<T>) {
        let _ = self.insert_counted(node);
    }

    /// [`insert`](Self::insert), also reporting which branch placed the node and how
    /// many rotations rebalancing cost (always 0 for [`InsertKind::Chain`]). The tree
    /// allocator's `attach` uses this for its transition-record `tree+` event; the
    /// operation itself is identical.
    pub(crate) fn insert_counted(&self, node: NonNull<T>) -> (InsertKind, u32) {
        let head = self.head_ptr();
        let node_base = T::node(node).as_ptr();
        let end = head;
        let mut last = head;
        let mut cur = self.root();
        let mut s = Side::Left;
        // EXPLICIT: BST descent to the insertion point; `cur`/`last`/`s` are the
        // state threaded down the tree, not expressible as an iterator.
        while cur != end {
            last = cur;
            // SAFETY: `cur != end` (the sentinel), so it is live.
            let cur_node = unsafe { NonNull::new_unchecked(cur) };
            let cur_typed = T::from_node(cur_node);
            // SAFETY: `node` is live but for its `NodeBase`, not written yet, which `cmp`
            // allows (caller-supplied); `cur_typed` is live (just established above).
            let ordering = unsafe { T::cmp(node, cur_typed) };
            match ordering {
                Ordering::Less => {
                    s = Side::Left;
                }
                Ordering::Greater => {
                    s = Side::Right;
                }
                Ordering::Equal => {
                    // SAFETY: `node_base` is the first field of a caller-supplied `T`, so
                    // aligned and valid for writes of a `NodeBase`, and not yet linked
                    // anywhere; `cur` is live.
                    unsafe { NodeBase::link_into_chain(node_base, cur) };
                    return (InsertKind::Chain, 0);
                }
            }
            // SAFETY: `cur` is live.
            cur = unsafe { NodeBase::child(cur, s) };
        }
        // SAFETY: `node_base` is the first field of a caller-supplied `T`, so aligned and
        // valid for writes of a `NodeBase`, and not yet linked anywhere; `last` is live.
        unsafe { NodeBase::attach_to(node_base, last, s) };
        // SAFETY: `head` is live; `node_base` is now a live, freshly-attached node.
        let rotations = unsafe { insert_fixup(head, node_base) };
        (InsertKind::Node, rotations)
    }

    /// Removes `node`. Ports `intrusive_multi_rbtree::do_erase`.
    // The tree allocator calls the counted form; the uncounted one serves the debug record
    // store and the tests, so a plain build has no caller.
    #[cfg_attr(not(feature = "debug-allocator"), allow(dead_code))]
    pub(crate) fn erase(&self, node: NonNull<T>) {
        let _ = self.erase_counted(node);
    }

    /// [`erase`](Self::erase), also reporting which branch removed the node and how
    /// many rotations rebalancing cost (always 0 for [`EraseKind::Link`] and
    /// [`EraseKind::Promote`]). The tree allocator's `detach` uses this for its
    /// transition-record `tree-` event; the operation itself is identical.
    pub(crate) fn erase_counted(&self, node: NonNull<T>) -> (EraseKind, u32) {
        let head = self.head_ptr();
        let node_base = T::node(node).as_ptr();
        // SAFETY: `node_base` is live (caller-supplied, currently in this tree).
        if unsafe { NodeBase::chained(node_base) } {
            // SAFETY: `node_base` is live.
            if !unsafe { NodeBase::is_attached(node_base) } {
                // Plain chain link, not the group's tree-attached representative:
                // O(1) removal, no tree structure touched.
                // SAFETY: `node_base` is live.
                debug_assert!(unsafe { NodeBase::child(node_base, Side::Left) }.is_null());
                // SAFETY: `node_base` is live.
                debug_assert!(unsafe { NodeBase::child(node_base, Side::Right) }.is_null());
                // SAFETY: `node_base` is live and chained (just checked above).
                unsafe { NodeBase::unlink_from_chain(node_base) };
                return (EraseKind::Link, 0);
            }
            // `node_base` is the group's tree-attached representative, and the group
            // has more members: promote the next chain member into its tree position.
            // SAFETY: `node_base` is live.
            let repl = unsafe { NodeBase::neighbour(node_base, Side::Right) };
            debug_assert!(repl != head);
            // SAFETY: `repl` is live (a live node's neighbour is always live).
            debug_assert!(!unsafe { NodeBase::is_attached(repl) });
            // SAFETY: `repl` is live.
            debug_assert!(unsafe { NodeBase::child(repl, Side::Left) }.is_null());
            // SAFETY: `repl` is live.
            debug_assert!(unsafe { NodeBase::child(repl, Side::Right) }.is_null());
            // SAFETY: `repl` is live; `node_base` is live and attached.
            unsafe { NodeBase::switch_with(repl, node_base) };
            // SAFETY: `node_base` is live and still chained (only its tree position
            // was taken over above; the chain links are untouched until this call).
            unsafe { NodeBase::unlink_from_chain(node_base) };
            return (EraseKind::Promote, 0);
        }
        // Genuine tree removal: `node_base` has no equal-key duplicates at all.
        let end = head;
        let mut repl = node_base;
        let mut s = Side::Left;
        // SAFETY: `node_base` is live.
        let right = unsafe { NodeBase::child(node_base, Side::Right) };
        if right != end {
            // SAFETY: `node_base` is live.
            let left = unsafe { NodeBase::child(node_base, Side::Left) };
            if left != end {
                repl = right;
                // SAFETY: `repl` is live (assigned from `right`, live above).
                let mut repl_left = unsafe { NodeBase::child(repl, Side::Left) };
                // EXPLICIT: descend to the in-order successor (leftmost of the right
                // subtree); `repl`/`repl_left` are the state threaded down the tree.
                while repl_left != end {
                    repl = repl_left;
                    // SAFETY: `repl` is live.
                    repl_left = unsafe { NodeBase::child(repl, Side::Left) };
                }
            }
            s = Side::Right;
        }
        // SAFETY: `repl` is live.
        debug_assert!(unsafe { NodeBase::child(repl, s.other()) } == end);
        // SAFETY: `repl` is live.
        let red = unsafe { NodeBase::red(repl) };
        // SAFETY: `repl` is live.
        let repl_child = unsafe { NodeBase::child(repl, s) };
        // SAFETY: `repl` is live and attached (it is either `node_base` itself, or a
        // node reached by descending real tree children from it — both attached).
        unsafe { NodeBase::substitute_with(repl, repl_child) };
        if repl != node_base {
            // SAFETY: `repl != node_base`; `node_base` is live and attached.
            unsafe { NodeBase::switch_with(repl, node_base) };
        }
        let rotations = if red {
            0
        } else {
            // SAFETY: `head` is live; `repl_child` is live (possibly the sentinel).
            unsafe { erase_fixup(head, repl_child) }
        };
        (EraseKind::Node, rotations)
    }

    /// The first element not ordered before `key` (`!(element < key)`). Ports
    /// `intrusive_multi_rbtree::do_lower_bound`.
    #[must_use]
    pub(crate) fn lower_bound(&self, key: &T::Key) -> Option<NonNull<T>> {
        let head = self.head_ptr();
        let end = head;
        let mut best = head;
        let mut cur = self.root();
        // EXPLICIT: BST descent narrowing the best-so-far bound; `cur`/`best` are the
        // state threaded down the tree, not expressible as an iterator.
        while cur != end {
            // SAFETY: `cur != end`, so it is live.
            let cur_node = unsafe { NonNull::new_unchecked(cur) };
            let cur_typed = T::from_node(cur_node);
            // SAFETY: `cur_typed` is live (just established above).
            let ordering = unsafe { T::cmp_key(cur_typed, key) };
            if ordering == Ordering::Less {
                // SAFETY: `cur` is live.
                cur = unsafe { NodeBase::child(cur, Side::Right) };
            } else {
                best = cur;
                // SAFETY: `cur` is live.
                cur = unsafe { NodeBase::child(cur, Side::Left) };
            }
        }
        if best == end {
            None
        } else {
            // SAFETY: `best != end`, so it is live.
            let best_node = unsafe { NonNull::new_unchecked(best) };
            Some(T::from_node(best_node))
        }
    }

    /// The first element ordered strictly after `key` (`element > key`). Ports
    /// `intrusive_multi_rbtree::do_upper_bound`.
    #[must_use]
    pub(crate) fn upper_bound(&self, key: &T::Key) -> Option<NonNull<T>> {
        let head = self.head_ptr();
        let end = head;
        let mut best = head;
        let mut cur = self.root();
        // EXPLICIT: BST descent narrowing the best-so-far bound; `cur`/`best` are the
        // state threaded down the tree, not expressible as an iterator.
        while cur != end {
            // SAFETY: `cur != end`, so it is live.
            let cur_node = unsafe { NonNull::new_unchecked(cur) };
            let cur_typed = T::from_node(cur_node);
            // SAFETY: `cur_typed` is live (just established above).
            let ordering = unsafe { T::cmp_key(cur_typed, key) };
            if ordering == Ordering::Greater {
                best = cur;
                // SAFETY: `cur` is live.
                cur = unsafe { NodeBase::child(cur, Side::Left) };
            } else {
                // SAFETY: `cur` is live.
                cur = unsafe { NodeBase::child(cur, Side::Right) };
            }
        }
        if best == end {
            None
        } else {
            // SAFETY: `best != end`, so it is live.
            let best_node = unsafe { NonNull::new_unchecked(best) };
            Some(T::from_node(best_node))
        }
    }

    /// The smallest-keyed element, or `None` if the tree is empty.
    #[must_use]
    // General-purpose API completeness (HPHA's `intrusive_multi_rbtree::begin()`);
    // `tree.rs`'s own dispatch always has a size key to search by (`lower_bound`),
    // never needs the unconditional minimum. Exercised by `block.rs`'s test suite.
    #[allow(dead_code)]
    pub(crate) fn minimum(&self) -> Option<NonNull<T>> {
        let head = self.head_ptr();
        // SAFETY: `head` is live.
        let node = unsafe { NodeBase::min_or_max(self.root(), Side::Left) };
        if node == head {
            None
        } else {
            // SAFETY: `node != head`, so it is a real node.
            Some(T::from_node(unsafe { NonNull::new_unchecked(node) }))
        }
    }

    /// Calls `visit` once for every element of the tree — each tree position **and** every
    /// equal-key duplicate chained onto it — in no particular order, changing nothing and
    /// **never dereferencing the sentinel**.
    ///
    /// That last property is the reason this exists. The tree's leaves (and the root's
    /// parent) point at the sentinel, and the ordinary navigation ([`succ`], `lower_bound`'s
    /// `is_nil` tests) *reads* it through those stored pointers. That is fine everywhere but
    /// inside `Drop`: `Drop::drop` receives a protected `&mut self`, and — worse — an
    /// `Orisnik` that was moved into a `Box` (as `oris_destroy` does) has been *retagged*, so
    /// every pointer stored in the tree before the move is foreign to it. Under Tree Borrows
    /// one foreign read of the sentinel makes the later deallocation of that `Box`
    /// undefined behaviour (found by Miri). Here the sentinel is recognised by *address*
    /// only, and the walk touches nothing but real nodes, which live outside `self`.
    ///
    /// The walk is iterative and needs no stack: it descends by child pointers and climbs by
    /// parent pointers (each node records which side of its parent it hangs on).
    ///
    /// [`succ`]: IntrusiveMultiRbTree::succ
    pub(crate) fn visit_all_readonly(&self, mut visit: impl FnMut(NonNull<T>)) {
        let head = self.head_ptr();
        // SAFETY: `head` is live and linked (`head_ptr`'s guarantee).
        let root = unsafe { NodeBase::child(head, Side::Left) };
        if root == head {
            return;
        }
        let mut cur = root;
        let mut descending = true;
        // EXPLICIT: an in-order walk by child and parent pointers; `cur`/`descending` are
        // the state, not expressible as an iterator over a structure that must not be
        // navigated through its sentinel.
        loop {
            if descending {
                // SAFETY: `cur` is a live, real node (never the sentinel: every assignment
                // below is guarded by a `!= head` test).
                let left = unsafe { NodeBase::child(cur, Side::Left) };
                if left != head {
                    cur = left;
                    continue;
                }
                Self::visit_group(cur, &mut visit);
                // SAFETY: `cur` is live and real.
                let right = unsafe { NodeBase::child(cur, Side::Right) };
                if right != head {
                    cur = right;
                    continue;
                }
                descending = false;
            } else {
                // SAFETY: `cur` is live and real.
                let parent = unsafe { NodeBase::parent(cur) };
                if parent == head {
                    return;
                }
                // SAFETY: `cur` is live and attached (it was reached through child
                // pointers, so it is a tree position, not a chained duplicate).
                let came_from = unsafe { NodeBase::parent_side(cur) };
                cur = parent;
                if came_from == Side::Left {
                    Self::visit_group(cur, &mut visit);
                    // SAFETY: `cur` is live and real (`parent != head`, checked above).
                    let right = unsafe { NodeBase::child(cur, Side::Right) };
                    if right != head {
                        cur = right;
                        descending = true;
                    }
                }
            }
        }
    }

    /// Visits `rep` and every duplicate chained onto it (the chain is a circular list
    /// through the group's own nodes and never includes the sentinel).
    fn visit_group(rep: *mut NodeBase, visit: &mut impl FnMut(NonNull<T>)) {
        let mut member = rep;
        // EXPLICIT: walks a circular chain back to its start; `member` is the state.
        loop {
            // SAFETY: `member` is a live node of the tree, hence non-null.
            let node = unsafe { NonNull::new_unchecked(member) };
            visit(T::from_node(node));
            // SAFETY: `member` is live.
            member = unsafe { NodeBase::neighbour(member, Side::Right) };
            if member == rep {
                return;
            }
        }
    }

    /// The tree-order successor of `node`, or `None` if `node` is the maximum.
    #[must_use]
    pub(crate) fn succ(&self, node: NonNull<T>) -> Option<NonNull<T>> {
        let head = self.head_ptr();
        let node_base = T::node(node).as_ptr();
        // SAFETY: `node_base` is live (caller-supplied, currently in this tree).
        let s = unsafe { NodeBase::pred_or_succ(node_base, Side::Right) };
        if s == head {
            None
        } else {
            // SAFETY: `s != head`, so it is a real node.
            Some(T::from_node(unsafe { NonNull::new_unchecked(s) }))
        }
    }
}

/// The next member of `node`'s equal-key chain (a node with no duplicates is its own
/// chain, so this returns `node` itself in that case). Distinct from
/// [`IntrusiveMultiRbTree::succ`] (true tree order) — ports `node_base::next()`, the
/// chain-neighbour overload, not `node_base::succ()`. A free function rather than a
/// tree method: the equal-key chain never touches the tree's sentinel, so no tree
/// state is needed — mirrors `list.rs`'s free-standing `unlink_node`.
#[must_use]
pub(crate) fn next<T: RbNode>(node: NonNull<T>) -> NonNull<T> {
    let node_base = T::node(node).as_ptr();
    // SAFETY: `node` is live (caller-supplied `NonNull`), hence so is its embedded
    // `NodeBase`.
    let next_base = unsafe { NodeBase::neighbour(node_base, Side::Right) };
    // SAFETY: `next_base` is live — a live node's chain neighbour is always live,
    // and the chain never includes the tree's sentinel (unlike true tree order).
    T::from_node(unsafe { NonNull::new_unchecked(next_base) })
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::cell::Cell;
    use std::collections::BTreeMap;

    thread_local! {
        /// Every [`NodeBase::rotate`] executed on this thread: an independent witness
        /// for the counts `insert_counted`/`erase_counted` report (the fixups count
        /// their own calls; this counts inside `rotate` itself).
        static ROTATIONS: Cell<u32> = const { Cell::new(0) };
    }

    /// Called from [`NodeBase::rotate`] in test builds only.
    pub(super) fn count_rotation() {
        ROTATIONS.with(|r| r.set(r.get() + 1));
    }

    fn rotations_witnessed() -> u32 {
        ROTATIONS.with(Cell::get)
    }

    #[repr(C)]
    struct TestNode {
        base: NodeBase,
        key: i32,
        id: u32,
    }

    // SAFETY: `base` is TestNode's first field (repr(C) guarantees offset 0).
    unsafe impl RbNode for TestNode {
        type Key = i32;

        unsafe fn cmp(this: NonNull<Self>, other: NonNull<Self>) -> Ordering {
            // SAFETY: caller guarantees `this` is live but for its `NodeBase`; reads `key`
            // alone, through no reference.
            let this_key = unsafe { (*this.as_ptr()).key };
            // SAFETY: caller guarantees `other` is live; same as above.
            let other_key = unsafe { (*other.as_ptr()).key };
            this_key.cmp(&other_key)
        }

        unsafe fn cmp_key(this: NonNull<Self>, key: &i32) -> Ordering {
            // SAFETY: caller guarantees `this` is live; short-lived shared ref.
            unsafe { this.as_ref().key.cmp(key) }
        }
    }

    fn boxed(key: i32, id: u32) -> NonNull<TestNode> {
        let boxed = Box::new(TestNode {
            base: NodeBase {
                children: [core::ptr::null_mut(); 2],
                neighbours: [core::ptr::null_mut(); 2],
                parent: TaggedPtr::null(),
            },
            key,
            id,
        });
        NonNull::new(Box::into_raw(boxed)).expect("Box::into_raw is never null")
    }

    /// Reads a live test node's key. Every call site below passes a node that is
    /// still linked into (or was just found in) a live tree, hence still alive.
    fn key_of(n: NonNull<TestNode>) -> i32 {
        // SAFETY: `n` is live — see this function's own doc.
        unsafe { n.as_ref().key }
    }

    /// # Safety
    /// `node` must have been leaked via `Box::into_raw` in `boxed` and not used again.
    unsafe fn drop_boxed(node: NonNull<TestNode>) {
        // SAFETY: forwarded from this function's own contract.
        unsafe { drop(Box::from_raw(node.as_ptr())) };
    }

    /// Structural checker: no red-red violations, equal black-height on every root-to-
    /// nil path, BST order property holds, chain membership matches key equality.
    /// Ports `DEBUG_MULTI_RBTREE`'s `check()`/`check_height()`, kept always-available
    /// under test rather than gated, per the plan's v0.1.0 Phase 3 test strategy.
    fn check_invariants<T: RbNode<Key = i32>>(tree: &IntrusiveMultiRbTree<T>) {
        let head = tree.head_ptr();
        // SAFETY: `head` is live and linked.
        assert!(unsafe { !NodeBase::red(head) }, "sentinel must be black");
        let root = tree.root();
        if root == head {
            return;
        }
        // SAFETY: `root` is live.
        assert!(unsafe { !NodeBase::red(root) }, "root must be black");
        check_node::<T>(root, i32::MIN, i32::MAX);
    }

    /// Recursively validates the BST-order and black-height invariants of the
    /// subtree rooted at `node`, whose keys are all within `[lo, hi]` (an
    /// intentionally loose bound: sibling subtrees can share a boundary key when
    /// duplicates exist, so this checks "no key strays outside its ancestors'
    /// bounds," not tight per-node bounds). Returns the subtree's black-height.
    fn check_node<T: RbNode<Key = i32>>(node: *mut NodeBase, lo: i32, hi: i32) -> u32 {
        // SAFETY: `node` is live (caller-supplied, reachable from a live tree).
        if unsafe { NodeBase::is_nil(node) } {
            return 0;
        }
        let typed = T::from_node(NonNull::new(node).expect("live node is non-null"));
        // SAFETY: `typed` is live.
        let key = unsafe { T::cmp_key(typed, &lo) };
        assert_ne!(key, Ordering::Less, "BST order violated (lo bound)");
        // SAFETY: `typed` is live.
        let key_hi = unsafe { T::cmp_key(typed, &hi) };
        assert_ne!(key_hi, Ordering::Greater, "BST order violated (hi bound)");
        // SAFETY: `node` is live.
        let red = unsafe { NodeBase::red(node) };
        // SAFETY: `node` is live.
        let left = unsafe { NodeBase::child(node, Side::Left) };
        // SAFETY: `node` is live.
        let right = unsafe { NodeBase::child(node, Side::Right) };
        if red {
            // SAFETY: `left`/`right` are live.
            assert!(unsafe { !NodeBase::red(left) }, "red node has a red child");
            // SAFETY: `right` is live.
            assert!(unsafe { !NodeBase::red(right) }, "red node has a red child");
        }
        let left_h = check_node::<T>(left, lo, hi);
        let right_h = check_node::<T>(right, lo, hi);
        assert_eq!(left_h, right_h, "unequal black-height across children");
        left_h + u32::from(!red)
    }

    /// `docs/errata/README.md` E12: [`NodeBase::set_parent_ptr`] keeps the two tag bits of
    /// the bytes a new node replaces. Only Miri sees `attach_to` or `link_into_chain` call
    /// it by mistake, as they set both bits next; this checks `init_parent` on its own.
    #[test]
    fn init_parent_ignores_the_bytes_it_replaces() {
        let mut parent = NodeBase::UNLINKED;
        let parent = &raw mut parent;
        let mut node = NodeBase {
            parent: TaggedPtr::new(parent, 0b11),
            ..NodeBase::UNLINKED
        };
        let node = &raw mut node;
        // SAFETY: `node` is live.
        unsafe { NodeBase::init_parent(node, core::ptr::null_mut()) };
        // SAFETY: `node` is live.
        let word = unsafe { NodeBase::raw_parent(node) };
        assert!(word.ptr().is_null());
        assert!(!word.bit(BIT_COLOUR), "the colour bit is clear");
        assert!(!word.bit(BIT_SIDE), "the side bit is clear");
    }

    #[test]
    fn new_tree_is_empty() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        assert!(tree.is_empty());
        assert!(tree.minimum().is_none());
        assert!(tree.lower_bound(&0).is_none());
    }

    #[test]
    fn single_insert_is_findable() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let a = boxed(5, 0);
        tree.insert(a);
        assert!(!tree.is_empty());
        assert_eq!(tree.minimum(), Some(a));
        assert_eq!(tree.lower_bound(&5), Some(a));
        check_invariants(&tree);
        tree.erase(a);
        assert!(tree.is_empty());
        // SAFETY: `a` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(a) };
    }

    #[test]
    fn ascending_insert_stress_maintains_invariants() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let nodes: Vec<_> = (0..200).map(|k| boxed(k, 0)).collect();
        for &n in &nodes {
            tree.insert(n);
            check_invariants(&tree);
        }
        assert_eq!(tree.minimum().map(key_of), Some(0));
        for &n in &nodes {
            tree.erase(n);
            check_invariants(&tree);
        }
        assert!(tree.is_empty());
        for n in nodes {
            // SAFETY: every node above was erased from `tree` in this same loop
            // before being dropped here.
            unsafe { drop_boxed(n) };
        }
    }

    #[test]
    fn descending_insert_stress_maintains_invariants() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let nodes: Vec<_> = (0..200).rev().map(|k| boxed(k, 0)).collect();
        for &n in &nodes {
            tree.insert(n);
            check_invariants(&tree);
        }
        for &n in &nodes {
            tree.erase(n);
            check_invariants(&tree);
        }
        assert!(tree.is_empty());
        for n in nodes {
            // SAFETY: erased above before being dropped here.
            unsafe { drop_boxed(n) };
        }
    }

    #[test]
    fn counted_insert_reports_branch_and_rotations() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let nodes = [boxed(1, 0), boxed(2, 1), boxed(3, 2), boxed(3, 3)];
        let [one, two, third, third_twin] = nodes;
        assert_eq!(tree.insert_counted(one), (InsertKind::Node, 0));
        assert_eq!(tree.insert_counted(two), (InsertKind::Node, 0));
        // 1-2-3 ascending: the classic single left rotation at the root.
        assert_eq!(tree.insert_counted(third), (InsertKind::Node, 1));
        assert_eq!(tree.insert_counted(third_twin), (InsertKind::Chain, 0));
        assert_eq!(tree.erase_counted(third), (EraseKind::Promote, 0));
        assert_eq!(tree.erase_counted(third_twin), (EraseKind::Node, 0));
        assert_eq!(tree.erase_counted(one), (EraseKind::Node, 0));
        assert_eq!(tree.erase_counted(two), (EraseKind::Node, 0));
        assert!(tree.is_empty());
        for n in nodes {
            // SAFETY: every node was erased above.
            unsafe { drop_boxed(n) };
        }

        // 3-1-2: the zig-zag case, a double rotation.
        let zig = [boxed(3, 0), boxed(1, 1), boxed(2, 2)];
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        assert_eq!(tree.insert_counted(zig[0]), (InsertKind::Node, 0));
        assert_eq!(tree.insert_counted(zig[1]), (InsertKind::Node, 0));
        assert_eq!(tree.insert_counted(zig[2]), (InsertKind::Node, 2));
        for n in zig {
            tree.erase(n);
            // SAFETY: just erased.
            unsafe { drop_boxed(n) };
        }
    }

    #[test]
    fn counted_operations_match_the_rotation_witness() {
        // How often each insert/erase branch ran.
        #[derive(Default, Debug)]
        struct Seen {
            chain: u32,
            attach: u32,
            link: u32,
            promote: u32,
            splice: u32,
        }
        // Same xorshift and decision logic as the stress test below, with keys drawn
        // from a narrow range so every insert/erase branch occurs, and a chain member
        // erased as often as a tree node.
        let mut state: u32 = 0x9e37_79b9;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state
        };
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let mut live: Vec<NonNull<TestNode>> = Vec::new();
        let mut seen = Seen::default();
        let mut reported = 0u32;
        let start = rotations_witnessed();
        for step in 0..2000u32 {
            // CAST: u32 -> i32, bounded to [0, 24) by the modulo.
            #[allow(clippy::as_conversions, clippy::cast_possible_wrap)]
            let key = (next() % 24) as i32;
            let before = rotations_witnessed();
            if live.is_empty() || next() % 3 != 0 {
                let n = boxed(key, step);
                let (kind, rotations) = tree.insert_counted(n);
                assert_eq!(
                    rotations,
                    rotations_witnessed() - before,
                    "insert at {step}"
                );
                match kind {
                    InsertKind::Chain => seen.chain += 1,
                    InsertKind::Node => seen.attach += 1,
                }
                reported += rotations;
                live.push(n);
            } else {
                // CAST: u32 -> usize, bounded by `live.len()` via the modulo.
                #[allow(clippy::as_conversions)]
                let idx = (next() as usize) % live.len();
                let n = live.swap_remove(idx);
                let (kind, rotations) = tree.erase_counted(n);
                assert_eq!(rotations, rotations_witnessed() - before, "erase at {step}");
                match kind {
                    EraseKind::Link => seen.link += 1,
                    EraseKind::Promote => seen.promote += 1,
                    EraseKind::Node => seen.splice += 1,
                }
                reported += rotations;
                // SAFETY: just erased.
                unsafe { drop_boxed(n) };
            }
            check_invariants(&tree);
        }
        assert_eq!(reported, rotations_witnessed() - start);
        assert!(reported > 0);
        let taken = [
            seen.chain,
            seen.attach,
            seen.link,
            seen.promote,
            seen.splice,
        ];
        assert!(taken.iter().all(|&k| k > 0), "branch never taken: {seen:?}");
        for n in live {
            tree.erase(n);
            // SAFETY: just erased.
            unsafe { drop_boxed(n) };
        }
    }

    #[test]
    fn pseudo_random_insert_erase_stress_matches_btreemap() {
        // A small xorshift PRNG, seeded fixed for reproducibility — no external RNG
        // dependency, matching the crate's determinism stance (ROADMAP.md's
        // cross-port invariant excludes non-value-affecting randomness like this test
        // harness's own seed, but the tree algorithm itself must stay a pure function
        // of the operation sequence, which this test cross-checks against BTreeMap).
        let mut state: u32 = 0x1234_5678;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state
        };

        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let mut oracle: BTreeMap<i32, Vec<NonNull<TestNode>>> = BTreeMap::new();
        let mut live: Vec<NonNull<TestNode>> = Vec::new();

        for step in 0..3000u32 {
            // CAST: u32 -> i32, narrow key range for frequent duplicate keys
            // (exercises the equal-key chain, not just distinct-key tree shape).
            // `% 32` bounds the value to [0, 32), which never wraps as i32.
            #[allow(clippy::as_conversions, clippy::cast_possible_wrap)]
            let key = (next() % 32) as i32;
            let insert = live.is_empty() || next() % 3 != 0;
            if insert {
                let n = boxed(key, step);
                tree.insert(n);
                oracle.entry(key).or_default().push(n);
                live.push(n);
            } else {
                // CAST: u32 -> usize, narrowing an index already bounded by
                // `live.len()` via the modulo below.
                #[allow(clippy::as_conversions)]
                let idx = (next() as usize) % live.len();
                let n = live.swap_remove(idx);
                let k = key_of(n);
                tree.erase(n);
                let bucket = oracle.get_mut(&k).expect("key present in oracle");
                let pos = bucket.iter().position(|&x| x == n).expect("node in bucket");
                bucket.remove(pos);
                if bucket.is_empty() {
                    oracle.remove(&k);
                }
                // SAFETY: `n` was just erased from `tree` above.
                unsafe { drop_boxed(n) };
            }
            check_invariants(&tree);
            assert_eq!(
                tree.minimum().map(key_of),
                oracle.keys().next().copied(),
                "minimum mismatch at step {step}"
            );
        }
        for n in live {
            tree.erase(n);
            // SAFETY: `n` was just erased from `tree` above.
            unsafe { drop_boxed(n) };
        }
    }

    /// Prints, on stdout, the exact same operation trace as
    /// `pseudo_random_insert_erase_stress_matches_btreemap` (same PRNG algorithm and
    /// seed, same insert/erase decision logic), but instead of checking against
    /// `BTreeMap`, prints the full in-order key sequence after every step —
    /// including equal-key chain enumeration order, via repeated `succ()` from
    /// `minimum()`, exactly what `intrusive_multi_rbtree<T>::begin()`/`++` walks in
    /// the C++ reference.
    ///
    /// This is a manual cross-validation tool, not an automated test — three ways:
    ///
    /// 1. **Against C++.** Run once (during this port's v0.1.0 Phase 3 development) against
    ///    a companion C++ harness that links the real, unmodified `Cpp/hpha.cpp` and
    ///    runs the identical PRNG-driven sequence through the actual
    ///    `intrusive_multi_rbtree`, printing the same format. All 3000 steps matched
    ///    byte-for-byte.
    /// 2. **Against `orisnitsa`.** `Zig/src/rbtree.zig`'s own
    ///    `"oracle cross-validation trace (manual tool, not an assertion)"` test
    ///    emits this exact same format (same PRNG, same decision logic, same print
    ///    shape) and was diffed byte-for-byte against a fresh run of this test during
    ///    `orisnitsa`'s own v0.1.0 Phase 3 — transitively validating the Zig port against
    ///    the C++ reference through this test's own prior validation, without
    ///    rebuilding the C++ harness. This is the live, ongoing use of this trace
    ///    format; re-run it on either side of a tree-shape change to either port.
    ///
    /// `#[ignore]`d because step 1 requires a separately-built C++ companion (not
    /// part of this crate or its CI) to be meaningful, and step 2's Zig counterpart
    /// is likewise excluded from `zig build test` by default (its own trace volume
    /// breaks that command's IPC protocol with the build runner — see that test's own
    /// doc comment) — run with `cargo test --lib -- --ignored --nocapture
    /// rbtree::tests::print_oracle_cross_validation_trace` and diff against a fresh
    /// run of either companion if `rbtree.rs`'s tree-shape logic is ever revisited.
    #[test]
    #[ignore = "manual C++ oracle cross-validation tool, not a self-contained test"]
    fn print_oracle_cross_validation_trace() {
        let mut state: u32 = 0x1234_5678;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state
        };

        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let mut live: Vec<NonNull<TestNode>> = Vec::new();

        for step in 0..3000u32 {
            #[allow(clippy::as_conversions, clippy::cast_possible_wrap)]
            let key = (next() % 32) as i32;
            let insert = live.is_empty() || next() % 3 != 0;
            if insert {
                let n = boxed(key, step);
                tree.insert(n);
                live.push(n);
            } else {
                #[allow(clippy::as_conversions)]
                let idx = (next() as usize) % live.len();
                let n = live.swap_remove(idx);
                tree.erase(n);
                // SAFETY: `n` was just erased from `tree` above.
                unsafe { drop_boxed(n) };
            }
            let mut trace_line = String::new();
            let mut cur = tree.minimum();
            while let Some(n) = cur {
                trace_line.push_str(&key_of(n).to_string());
                trace_line.push(' ');
                cur = tree.succ(n);
            }
            println!("{trace_line}");
        }
        for n in live {
            tree.erase(n);
            // SAFETY: `n` was just erased from `tree` above.
            unsafe { drop_boxed(n) };
        }
    }

    #[test]
    fn duplicate_keys_chain_and_all_erase_cleanly() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let a = boxed(7, 0);
        let b = boxed(7, 1);
        let c = boxed(7, 2);
        tree.insert(a);
        tree.insert(b);
        tree.insert(c);
        check_invariants(&tree);
        // Exactly one of the three is tree-attached; lower_bound(7) finds it.
        let found = tree.lower_bound(&7).expect("key 7 present");
        assert_eq!(key_of(found), 7);
        tree.erase(a);
        check_invariants(&tree);
        assert_eq!(tree.lower_bound(&7).map(key_of), Some(7));
        tree.erase(b);
        check_invariants(&tree);
        assert_eq!(tree.lower_bound(&7).map(key_of), Some(7));
        tree.erase(c);
        check_invariants(&tree);
        assert!(tree.lower_bound(&7).is_none());
        assert!(tree.is_empty());
        // SAFETY: `a` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(a) };
        // SAFETY: `b` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(b) };
        // SAFETY: `c` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(c) };
    }

    #[test]
    fn lower_and_upper_bound_semantics() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let nodes: Vec<_> = [10, 20, 20, 30].into_iter().map(|k| boxed(k, 0)).collect();
        for &n in &nodes {
            tree.insert(n);
        }
        assert_eq!(tree.lower_bound(&15).map(key_of), Some(20));
        assert_eq!(tree.lower_bound(&20).map(key_of), Some(20));
        assert_eq!(tree.upper_bound(&20).map(key_of), Some(30));
        assert!(tree.upper_bound(&30).is_none());
        assert!(tree.lower_bound(&31).is_none());
        for n in nodes {
            tree.erase(n);
            // SAFETY: `n` was just erased from `tree` above.
            unsafe { drop_boxed(n) };
        }
    }

    #[test]
    fn succ_walks_duplicates_then_tree_order() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let ten_a = boxed(10, 0);
        let ten_b = boxed(10, 1);
        let twenty = boxed(20, 2);
        tree.insert(ten_a);
        tree.insert(ten_b);
        tree.insert(twenty);
        let first_ten = tree.lower_bound(&10).expect("key 10 present");
        let after_first = tree.succ(first_ten).expect("has a successor");
        assert_eq!(key_of(after_first), 10);
        let after_second = tree.succ(after_first).expect("has a successor");
        assert_eq!(key_of(after_second), 20);
        assert!(tree.succ(after_second).is_none());
        tree.erase(ten_a);
        tree.erase(ten_b);
        tree.erase(twenty);
        // SAFETY: `ten_a` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(ten_a) };
        // SAFETY: `ten_b` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(ten_b) };
        // SAFETY: `twenty` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(twenty) };
    }

    /// A node that lives on the test's stack, for a test that ends in a panic: nothing leaks.
    #[cfg(debug_assertions)]
    fn on_stack(key: i32) -> TestNode {
        TestNode {
            base: NodeBase::UNLINKED,
            key,
            id: 0,
        }
    }

    /// The node `pred_or_succ` gives to the left of `node`.
    fn pred(node: *mut NodeBase) -> *mut NodeBase {
        // SAFETY: every caller passes a live node of a tree, or the sentinel of one that is
        // not empty. Only the two tests of E14 ask from the smallest element, where the
        // assertion stops the call.
        unsafe { NodeBase::pred_or_succ(node, Side::Left) }
    }

    /// Nothing in the crate walks to the left. From the sentinel, as HPHA's `--end()`, the
    /// walk starts at the largest element; it visits each element once, in decreasing order.
    #[test]
    fn walking_back_visits_every_element_once_in_decreasing_order() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let keys = [50, 20, 70, 20, 10, 60, 10, 20, 90, 30, 90, 80, 40, 10];
        let nodes: Vec<_> = (0..).zip(keys).map(|(id, k)| boxed(k, id)).collect();
        for &node in &nodes {
            tree.insert(node);
        }
        // Each round removes one element, so the tree takes many shapes.
        for (gone, &erased) in nodes.iter().enumerate() {
            let live = nodes.get(gone..).expect("gone is an index of nodes");
            let mut at = tree.head_ptr();
            let mut seen = Vec::new();
            for _ in live {
                at = pred(at);
                assert_ne!(at, tree.head_ptr());
                seen.push(NonNull::new(at).expect("live").cast::<TestNode>());
            }
            assert!(seen.is_sorted_by_key(|&n| core::cmp::Reverse(key_of(n))));
            // SAFETY: `at` is the last node visited, live.
            let before_last = unsafe { NodeBase::neighbour(at, Side::Left) };
            // The last node is the one `pred_or_succ`'s contract names.
            // SAFETY: a live node's neighbour is live.
            assert!(unsafe { NodeBase::is_attached(before_last) });
            seen.sort_unstable();
            let mut all = live.to_vec();
            all.sort_unstable();
            assert_eq!(seen, all);
            tree.erase(erased);
            // SAFETY: `erased` was just erased from `tree`, and no later round has it.
            unsafe { drop_boxed(erased) };
        }
    }

    /// `docs/errata/README.md` E14: without the assertion, this call never ends.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "no node comes before the smallest element")]
    fn no_predecessor_of_the_only_element() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let mut only = on_stack(10);
        let only = NonNull::from(&mut only);
        tree.insert(only);
        let _ = pred(TestNode::node(only).as_ptr());
    }

    /// `docs/errata/README.md` E14: without the assertion, this call returns a node. The
    /// rotation has written the sentinel's own side and parent.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "no node comes before the smallest element")]
    fn no_predecessor_of_the_smallest_of_three() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let (mut a, mut b, mut c) = (on_stack(10), on_stack(20), on_stack(30));
        let smallest = NonNull::from(&mut a);
        tree.insert(smallest);
        tree.insert(NonNull::from(&mut b));
        tree.insert(NonNull::from(&mut c));
        let _ = pred(TestNode::node(smallest).as_ptr());
    }

    #[test]
    fn next_walks_equal_key_chain_and_wraps() {
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let single = boxed(5, 0);
        tree.insert(single);
        // A node with no duplicates is its own one-element chain.
        assert_eq!(next(single), single);

        let ten_a = boxed(10, 1);
        let ten_b = boxed(10, 2);
        let ten_c = boxed(10, 3);
        tree.insert(ten_a);
        tree.insert(ten_b);
        tree.insert(ten_c);
        // The chain is circular over exactly the three equal-key members, in some
        // order — walking `next` three times returns to the start, and never visits
        // `single` (a different key) along the way.
        let step1 = next(ten_a);
        let step2 = next(step1);
        let step3 = next(step2);
        assert_eq!(step3, ten_a);
        let visited = [ten_a, step1, step2];
        assert!(visited.contains(&ten_b));
        assert!(visited.contains(&ten_c));

        tree.erase(single);
        tree.erase(ten_a);
        tree.erase(ten_b);
        tree.erase(ten_c);
        // SAFETY: `single` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(single) };
        // SAFETY: `ten_a` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(ten_a) };
        // SAFETY: `ten_b` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(ten_b) };
        // SAFETY: `ten_c` was erased from `tree` above and is not referenced again.
        unsafe { drop_boxed(ten_c) };
    }

    /// `visit_all_readonly` reaches every element — every tree position and every chained
    /// equal-key duplicate — exactly once, on empty, single-node, all-equal and heavily
    /// duplicated trees, and again after removals reshape them.
    #[test]
    fn visit_all_readonly_reaches_every_element_exactly_once() {
        use std::collections::BTreeSet;

        fn visited_ids(tree: &IntrusiveMultiRbTree<TestNode>) -> Vec<u32> {
            let mut ids = Vec::new();
            tree.visit_all_readonly(|node| {
                // SAFETY: `node` is live (handed out by the tree).
                ids.push(unsafe { node.as_ref().id });
            });
            ids.sort_unstable();
            ids
        }

        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        assert!(
            visited_ids(&tree).is_empty(),
            "an empty tree visits nothing"
        );

        // Key spaces from "everything equal" through "mostly distinct".
        for key_space in [1_u32, 3, 40, 100_000] {
            let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
            let mut rng = crate::rand::VintageRand::new(7 + key_space);
            let mut nodes = Vec::new();
            for id in 0..300_u32 {
                let key = i32::try_from(rng.next() % key_space).expect("fits");
                let node = boxed(key, id);
                tree.insert(node);
                nodes.push(node);
            }
            let expected: Vec<u32> = (0..300).collect();
            assert_eq!(visited_ids(&tree), expected, "key space {key_space}");

            // Remove every third node (mixing chained and tree-position removals) and
            // check again: the walk must follow the reshaped tree, not a stale one.
            let mut remaining: BTreeSet<u32> = (0..300).collect();
            for (index, node) in nodes.iter().enumerate() {
                if index % 3 == 0 {
                    tree.erase(*node);
                    remaining.remove(&u32::try_from(index).expect("fits"));
                }
            }
            let expected: Vec<u32> = remaining.iter().copied().collect();
            assert_eq!(
                visited_ids(&tree),
                expected,
                "key space {key_space}, after removals"
            );
            for node in nodes {
                // SAFETY: each node was leaked by `boxed` and is not used again; the tree
                // is dropped without further use.
                unsafe { drop_boxed(node) };
            }
        }
    }

    /// Appends the shape of the subtree at `n` to `out`, preorder, in the notation
    /// `Lean/Tools/XCheck.lean` reads: `(<R|B> <key> <left> <right>)`, `.` for the sentinel.
    fn write_shape(head: *mut NodeBase, n: *mut NodeBase, out: &mut String) {
        if n == head {
            out.push('.');
            return;
        }
        // SAFETY: `n != head`, so it is a live node of the tree being printed.
        let colour = if unsafe { NodeBase::red(n) } {
            "(R "
        } else {
            "(B "
        };
        out.push_str(colour);
        // SAFETY: `n` is a live, non-null node (above).
        let node = unsafe { NonNull::new_unchecked(n) };
        out.push_str(&key_of(TestNode::from_node(node)).to_string());
        out.push(' ');
        // SAFETY: `n` is live; reads one child link.
        let left = unsafe { NodeBase::child(n, Side::Left) };
        write_shape(head, left, out);
        out.push(' ');
        // SAFETY: `n` is live; reads one child link.
        let right = unsafe { NodeBase::child(n, Side::Right) };
        write_shape(head, right, out);
        out.push(')');
    }

    /// Appends `p`, a pointer read out of a node or the sentinel, in the notation
    /// `Lean/Tools/XCheck.lean` reads: `h` for the sentinel, `-` for null, otherwise the
    /// test node's id.
    fn write_ref(head: *mut NodeBase, p: *mut NodeBase, out: &mut String) {
        if p == head {
            out.push('h');
        } else if let Some(node) = NonNull::new(p) {
            // SAFETY: every non-sentinel pointer the cross-check trace prints is a test node
            // the producer boxed and has not freed (it frees them all only at its end).
            let id = unsafe { TestNode::from_node(node).as_ref().id };
            out.push_str(&id.to_string());
        } else {
            out.push('-');
        }
    }

    /// Appends the ids of `n`'s equal-key chain read along `neighbours[s]`, from `n`'s
    /// neighbour round to (not including) `n` itself, space-separated.
    fn write_chain(n: *mut NodeBase, s: Side, out: &mut String) {
        // SAFETY: `n` is a live test node; reads one neighbour link.
        let mut m = unsafe { NodeBase::neighbour(n, s) };
        let mut first = true;
        // A chain longer than every node ever boxed means a broken ring; stop rather
        // than loop forever.
        for _ in 0..100_000 {
            if m == n {
                return;
            }
            if !first {
                out.push(' ');
            }
            first = false;
            write_ref(core::ptr::null_mut(), m, out);
            // SAFETY: `m` is a member of `n`'s chain, hence a live test node.
            m = unsafe { NodeBase::neighbour(m, s) };
        }
        panic!("equal-key chain does not close");
    }

    /// Appends the subtree at `n` in the heap notation `Lean/Tools/XCheck.lean` reads:
    /// `(<R|B> <id> <parent> <L|R> [<chain forwards>|<chain backwards>] <left> <right>)`
    /// for a node (its tagged `parent` word's pointer and side bit, and its chain read
    /// along `neighbours[Right]` then `neighbours[Left]`), `.` for the sentinel.
    fn write_heap_shape(head: *mut NodeBase, n: *mut NodeBase, out: &mut String) {
        if n == head {
            out.push('.');
            return;
        }
        // SAFETY: `n != head`, so it is a live node of the tree being printed.
        out.push_str(if unsafe { NodeBase::red(n) } {
            "(R "
        } else {
            "(B "
        });
        write_ref(head, n, out);
        out.push(' ');
        // SAFETY: `n` is live; reads its parent pointer.
        write_ref(head, unsafe { NodeBase::parent(n) }, out);
        // SAFETY: `n` is live and attached (it is in the tree).
        out.push_str(match unsafe { NodeBase::parent_side(n) } {
            Side::Left => " L [",
            Side::Right => " R [",
        });
        write_chain(n, Side::Right, out);
        out.push('|');
        write_chain(n, Side::Left, out);
        out.push_str("] ");
        // SAFETY: `n` is live; reads one child link.
        write_heap_shape(head, unsafe { NodeBase::child(n, Side::Left) }, out);
        out.push(' ');
        // SAFETY: `n` is live; reads one child link.
        write_heap_shape(head, unsafe { NodeBase::child(n, Side::Right) }, out);
        out.push(')');
    }

    /// The trace the Lean model is checked against (`Lean/Tools/XCheck.lean`, run by the
    /// `xcheck` job of `.github/workflows/lean-ci.yml`).
    ///
    /// Runs a PRNG-driven sequence of inserts and erases and prints one line per operation:
    ///
    /// ```text
    /// XC <I|E> <id> <key> <rotations> <C|N|L|P> <key shape> | <heap shape> | <sentinel>
    /// ```
    ///
    /// - the operation, the node's id and key, the rotation count and kind
    ///   `insert_counted`/`erase_counted` reported (`InsertKind` `Chain`/`Node`, `EraseKind`
    ///   `Link`/`Promote`/`Node`);
    /// - the whole tree of keys with every node's colour (`write_shape`), which the
    ///   zipper model (`Oris/RB/Fixup.lean`) must reproduce;
    /// - the whole tree again, by node id, with every node's tagged `parent` word and
    ///   equal-key chain (`write_heap_shape`), which the heap model (`Oris/RB/Heap/Model.lean`)
    ///   must reproduce;
    /// - the sentinel's own `parent` word: its pointer, side and colour bit (the scratch
    ///   fields `substitute_with`, `switch_with` and `rotate` write), then its right child
    ///   link and its two neighbour links, which no operation should write (each must
    ///   print as the sentinel itself).
    ///
    /// The last line is `XC-END <steps> <erases>`, so a truncated trace fails the check.
    ///
    /// The sequence is built to reach every path of the pointer code:
    /// - keys repeat (one insert in four reuses a live key), so equal-key chains form and
    ///   every `Chain`, `Link` and `Promote` branch runs;
    /// - the tree's size goes through phases, growing to a random target of up to 150
    ///   nodes and shrinking, every other time down to empty, so the fix-ups also run on
    ///   small trees, where they reach the root (the loop ending at the root, and rotations
    ///   at the root during `erase_fixup`, which the consumer counts and requires);
    /// - no node is freed before the end and ids are never reused, so every pointer the
    ///   trace prints, the sentinel's scratch `parent` included (it can name a node erased
    ///   long before), names one allocated node.
    ///
    /// `#[ignore]`d because it is a producer, not an assertion: the check is made by the
    /// Lean consumer, which also requires that every kind and every rotation count occurs.
    /// `Lean/CLAUDE.md` gives the exact pipeline (run from `Lean/`, this test selected
    /// through `--manifest-path ../Rust/Cargo.toml`, its `XC` lines piped into
    /// `lake exe xcheck`).
    ///
    /// Under Miri it runs 1,000 steps instead of 20,000, which include a first drain to
    /// empty and every fix-up case, so the pointer code runs under the soundness gate (the
    /// `miri` job of `.github/workflows/rust-ci.yml` runs it, with `--ignored`), where the
    /// full run takes hours. The cross-check itself always runs natively, at full length.
    #[test]
    #[ignore = "trace producer for the Lean model cross-check (Lean/Tools/XCheck.lean)"]
    fn print_lean_model_cross_check_trace() {
        // See this function's doc for why Miri runs fewer steps.
        const STEPS: u32 = if cfg!(miri) { 1_000 } else { 20_000 };
        const MAX_LIVE: usize = 150;
        let mut state: u32 = 0x2545_f491;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state
        };
        // `x % n` as an index or a count.
        let below = |x: u32, n: usize| usize::try_from(x).expect("u32 fits in usize") % n;
        let tree: IntrusiveMultiRbTree<TestNode> = IntrusiveMultiRbTree::new();
        let head = tree.head_ptr();
        // Every node boxed so far, freed only at the end (see this function's doc).
        let mut nodes: Vec<NonNull<TestNode>> = Vec::new();
        let mut live: Vec<NonNull<TestNode>> = Vec::new();
        let mut growing = true;
        let mut target = 1 + below(next(), MAX_LIVE);
        let mut phase: u32 = 0;
        let mut erases: u32 = 0;
        for step in 0..STEPS {
            if growing && live.len() >= target {
                growing = false;
                phase += 1;
                // Every other shrinking phase drains the tree to empty.
                target = if phase % 4 == 1 {
                    0
                } else {
                    below(next(), live.len())
                };
            } else if !growing && live.len() <= target {
                growing = true;
                phase += 1;
                target = 1 + below(next(), MAX_LIVE);
            }
            let insert_odds = if growing { 4 } else { 1 };
            let insert = live.is_empty() || (live.len() < MAX_LIVE && next() % 5 < insert_odds);
            let (op, n, kind, rotations) = if insert {
                let key = if !live.is_empty() && next() % 4 == 0 {
                    let i = below(next(), live.len());
                    key_of(*live.get(i).expect("i < live.len()"))
                } else {
                    i32::try_from(next() % 1000).expect("below 1000")
                };
                let n = boxed(key, step);
                nodes.push(n);
                let (kind, rotations) = tree.insert_counted(n);
                live.push(n);
                let kind = match kind {
                    InsertKind::Chain => 'C',
                    InsertKind::Node => 'N',
                };
                ('I', n, kind, rotations)
            } else {
                let n = live.swap_remove(below(next(), live.len()));
                let (kind, rotations) = tree.erase_counted(n);
                erases += 1;
                let kind = match kind {
                    EraseKind::Link => 'L',
                    EraseKind::Promote => 'P',
                    EraseKind::Node => 'N',
                };
                ('E', n, kind, rotations)
            };
            // SAFETY: `n` was boxed by this test and is freed only at its end.
            let node = unsafe { n.as_ref() };
            let (id, key) = (node.id, node.key);
            let mut trace_line = format!("XC {op} {id} {key} {rotations} {kind} ");
            write_shape(head, tree.root(), &mut trace_line);
            trace_line.push_str(" | ");
            write_heap_shape(head, tree.root(), &mut trace_line);
            trace_line.push_str(" | ");
            // SAFETY: the sentinel is live; reads its `parent` pointer, which `write_ref`
            // prints without dereferencing it unless it names a test node.
            let head_parent = unsafe { NodeBase::parent(head) };
            write_ref(head, head_parent, &mut trace_line);
            // SAFETY: the sentinel is live; reads its tagged `parent` word's side bit.
            let head_right = unsafe { NodeBase::raw_parent(head) }.bit(BIT_SIDE);
            trace_line.push_str(if head_right { " R" } else { " L" });
            // SAFETY: the sentinel is live; reads its colour bit.
            let head_red = unsafe { NodeBase::red(head) };
            trace_line.push_str(if head_red { "R" } else { "B" });
            // The sentinel's right child and neighbour links, which `write_ref` prints without
            // dereferencing them unless they name a test node.
            let head_links = [
                // SAFETY: the sentinel is live; reads its right child link.
                unsafe { NodeBase::child(head, Side::Right) },
                // SAFETY: the sentinel is live; reads its left neighbour link.
                unsafe { NodeBase::neighbour(head, Side::Left) },
                // SAFETY: the sentinel is live; reads its right neighbour link.
                unsafe { NodeBase::neighbour(head, Side::Right) },
            ];
            for link in head_links {
                trace_line.push(' ');
                write_ref(head, link, &mut trace_line);
            }
            println!("{trace_line}");
        }
        println!("XC-END {STEPS} {erases}");
        for n in live {
            tree.erase(n);
        }
        for n in nodes {
            // SAFETY: every node was leaked by `boxed`, is out of the tree, and is not
            // used again.
            unsafe { drop_boxed(n) };
        }
    }
}
