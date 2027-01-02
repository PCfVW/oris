-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Arith
import Oris.RB.Heap.Model

/-!
# The memory layer's model: the word memory, `block.rs` and `list.rs`

Step 2a of the memory layer (`Lean/docs/memory-layer.md`, §5 and §9), made generic over the
memory at step 2b (§10). One memory holds every word `tree.rs` touches: block headers, list
links, tree nodes and payloads (§2, decision 2).
Every function below transcribes one function of `Rust/src/block.rs` or `Rust/src/list.rs`,
**one memory write per Rust write, in the Rust's order**, with every read where the Rust reads
it.

## The model

- An address is a `Nat` (`Oris.RB.Heap.Addr`), with `0` as null, as in the heap layer; a word is
  a `BitVec 64` (`Oris.Arith.Usize`). The memory holds a word at every address. It is
  addressed by byte, and every word `tree.rs` reads or writes starts at a multiple of 8, so
  `rd m a` is the word at bytes `a` to `a + 7`; two words 8 bytes apart do not overlap.
- The model is generic over the memory's representation (`WordMem`: read, write, zero a region),
  and its theorems are to assume only the laws (`LawfulWordMem`). The function memory `Mem`
  (`Addr → Word`) is the one the kernel-checked runs use (`Mem/Smoke.lean`); compiled, it gets
  slower with every write, so the corpus replay uses a hash map (`Mem/HashMem.lean`).
- A block header at `bl` is two words: `prev` at `bl`, `size_and_flags` at `bl + 8`. Its
  accessors are built on `Arith.lean`'s header-word functions (`hdrSize`, `hdrSetSize`,
  `hdrUsed`, `hdrSetUsed`, `hdrSetUnused`), whose theorems state the bit-level facts.
- A pointer stored in a word is its address as a word (`ofAddr`), read back with `toAddr`.
- A list link at `l` is two words: `prev` at `l`, `next` at `l + 8`.

## Departures

- **Addresses are `Nat`.** The Rust's pointer offsets are `usize` additions that are undefined
  behaviour on overflow; here they are `Nat` additions, equal to the Rust's wherever no sum
  wraps, which `Arith.lean`'s theorems give from the address bound (`docs/memory-layer.md`,
  decision 6). `ofAddr` keeps an address's low 64 bits, which is the address itself below
  `2^64`.
- **`set_next`'s and `init_next`'s subtraction** `next - mem` is `Nat`'s, which truncates at 0
  where the Rust's `debug_assert!` (next at or after `mem`) rules the case out (`setNext`,
  `initNext`).
- **`headerOf`'s subtraction** `p - 16` is `Nat`'s, which truncates at 0 where the Rust's
  `byte_sub` below an allocation's start would be undefined behaviour; its contract (`p` is a
  live block's payload) rules the case out.

## Not modelled

- The `debug_assert!`s (`set_size`'s and `init_next`'s multiple of 4, `set_next`'s and
  `init_next`'s order).
- Uninitialised memory. `rd` always returns a word, so the model cannot show a read of one that was
  never written (`docs/errata/README.md` E12 is such a read).
-/

namespace Oris.Mem

open Oris.Arith (Usize BLOCK_HEADER hdrSize hdrSetSize hdrUsed hdrSetUsed hdrSetUnused)
open Oris.RB.Heap (Addr null)

/-- A machine word: Rust's `usize`. -/
abbrev Word := Usize

/-- A memory: a word at every byte address (only multiples of 8 are used), as any
representation `σ` that can read a word, write one, and zero a region. The model is generic over
it: proofs and the kernel-checked runs use the function memory (`Mem`), the corpus replay a hash
map (`Mem/HashMem.lean`). What the model may assume of a memory is `LawfulWordMem`. -/
class WordMem (σ : Type) where
  /-- The memory before anything is written: every word 0. -/
  empty : σ
  /-- The word at `a`. -/
  rd : σ → Addr → Word
  /-- The memory after writing `w` at `a`: one Rust write. -/
  wr : σ → Addr → Word → σ
  /-- The memory after the OS zeroes the `n` bytes from `base` (`os::map`'s effect). -/
  zero : σ → Addr → Nat → σ

export WordMem (rd wr zero)

/-- The laws of a memory: what a word read returns after a write, after a zeroing, and at the
start. Every theorem about the model assumes these, never a representation. -/
class LawfulWordMem (σ : Type) [WordMem σ] : Prop where
  /-- Nothing written yet: every word is 0. -/
  rd_empty : ∀ a, rd (WordMem.empty : σ) a = 0
  /-- A write is read back. -/
  rd_wr_self : ∀ (m : σ) a w, rd (wr m a w) a = w
  /-- A write changes no other address. -/
  rd_wr_ne : ∀ (m : σ) a b w, b ≠ a → rd (wr m a w) b = rd m b
  /-- A zeroing zeroes its region and changes nothing else. -/
  rd_zero : ∀ (m : σ) base n a,
    rd (zero m base n) a = if base ≤ a ∧ a < base + n then 0 else rd m a

/-- The function memory: a word at every address, a write a function update. -/
abbrev Mem := Addr → Word

instance : WordMem Mem where
  empty := fun _ => 0
  rd m a := m a
  wr m a w := fun b => if b = a then w else m b
  zero m base n := fun a => if base ≤ a ∧ a < base + n then 0 else m a

instance : LawfulWordMem Mem where
  rd_empty _ := rfl
  rd_wr_self m a w := by show (if a = a then w else m a) = w; simp
  rd_wr_ne m a b w h := by show (if b = a then w else m b) = m b; simp [h]
  rd_zero _ _ _ _ := rfl

variable {σ : Type} [WordMem σ]

/-- A pointer as the word that stores it. -/
def ofAddr (a : Addr) : Word := BitVec.ofNat 64 a

/-- The pointer a word stores. -/
def toAddr (w : Word) : Addr := w.toNat

/-! ## `block.rs` `BlockHeader` -/

/-- `BlockHeader::raw_size_and_flags`'s word: `size_and_flags`, the header's second word. -/
def sfAddr (bl : Addr) : Addr := bl + 8

/-- `BlockHeader::size`: `raw_size_and_flags(this) & SIZE_MASK`. -/
def size (m : σ) (bl : Addr) : Usize := hdrSize (rd m (sfAddr bl))

/-- `BlockHeader::set_size`: `flags = raw_size_and_flags(this) & !SIZE_MASK`, then
`raw_set_size_and_flags(this, flags | size)`: a read-modify-write of `size_and_flags`. -/
def setSize (m : σ) (bl : Addr) (s : Usize) : σ :=
  wr m (sfAddr bl) (hdrSetSize (rd m (sfAddr bl)) s)

/-- `BlockHeader::mem`: `this.byte_add(size_of::<BlockHeader>())`. No memory access. -/
def mem (bl : Addr) : Addr := bl + BLOCK_HEADER.toNat

/-- `BlockHeader::next`: `mem.byte_add(size)`, reading the size. -/
def next (m : σ) (bl : Addr) : Addr := mem bl + (size m bl).toNat

/-- `BlockHeader::set_next`: `size = next.addr() - mem.addr()`, then `set_size`. The subtraction
truncates at 0 where the Rust's `debug_assert!` rules it out (a departure, module doc). -/
def setNext (m : σ) (bl n : Addr) : σ := setSize m bl (BitVec.ofNat 64 (n - mem bl))

/-- `BlockHeader::init_next`, `set_next` for a header being created: `size = next.addr() -
mem.addr()`, then `raw_set_size_and_flags(this, size)`. It writes the whole word, both flag bits
clear, and reads nothing (`docs/errata/README.md` E12). The subtraction truncates at 0 as in
`setNext` (a departure, module doc). -/
def initNext (m : σ) (bl n : Addr) : σ := wr m (sfAddr bl) (BitVec.ofNat 64 (n - mem bl))

/-- `BlockHeader::prev`: `raw_prev(this)`, the header's first word. -/
def prev (m : σ) (bl : Addr) : Addr := toAddr (rd m bl)

/-- `BlockHeader::set_prev`: `raw_set_prev(this, prev)`. -/
def setPrev (m : σ) (bl p : Addr) : σ := wr m bl (ofAddr p)

/-- `BlockHeader::used`: `(raw_size_and_flags(this) & BL_USED) != 0`. -/
def used (m : σ) (bl : Addr) : Bool := hdrUsed (rd m (sfAddr bl))

/-- `BlockHeader::set_used`: `raw_size_and_flags(this) | BL_USED`, written back. -/
def setUsed (m : σ) (bl : Addr) : σ := wr m (sfAddr bl) (hdrSetUsed (rd m (sfAddr bl)))

/-- `BlockHeader::set_unused`: `raw_size_and_flags(this) & !BL_USED`, written back. -/
def setUnused (m : σ) (bl : Addr) : σ :=
  wr m (sfAddr bl) (hdrSetUnused (rd m (sfAddr bl)))

/-- `BlockHeader::unlink`: `next = next(this)`, `prev = prev(this)`, `set_prev(next, prev)`,
`set_next(prev, next)`. Nothing in `this` is written: `this` becomes dead bytes of `prev`'s
payload. -/
def unlink (m : σ) (this : Addr) : σ :=
  let nx := next m this
  let pv := prev m this
  let m := setPrev m nx pv
  setNext m pv nx

/-- `BlockHeader::link_after`: `set_prev(this, link)`; `link_next = next(link)`;
`init_next(this, link_next)`; `this_next = next(this)`; `set_prev(this_next, this)`;
`this_prev = prev(this)`; `set_next(this_prev, this)`. Every word of `this` is written before it is
read, so what it held does not matter (`linkAfter_congr`), and its flag bits end up clear. -/
def linkAfter (m : σ) (this link : Addr) : σ :=
  let m := setPrev m this link
  let linkNext := next m link
  let m := initNext m this linkNext
  let thisNext := next m this
  let m := setPrev m thisNext this
  let thisPrev := prev m this
  setNext m thisPrev this

/-- `block.rs` `ptr_get_block_header` and `FreeNode::get_block`:
`ptr.byte_sub(size_of::<BlockHeader>())`. No memory access. `Nat`'s subtraction, which truncates
at 0 (see the module doc's departures). -/
def headerOf (p : Addr) : Addr := p - BLOCK_HEADER.toNat

/-! ## `list.rs` -/

/-- A list link's `next` word. -/
def linkNextAddr (l : Addr) : Addr := l + 8

/-- `ListLink::next`: `(*this).next`. -/
def linkNext (m : σ) (l : Addr) : Addr := toAddr (rd m (linkNextAddr l))

/-- `ListLink::prev`: `(*this).prev`. -/
def linkPrev (m : σ) (l : Addr) : Addr := toAddr (rd m l)

/-- `ListLink::unlink`: `next = (*this).next`, `prev = (*this).prev`, `(*next).prev = prev`,
`(*prev).next = next`. `this`'s own words are not cleared. -/
def linkUnlink (m : σ) (this : Addr) : σ :=
  let nx := linkNext m this
  let pv := linkPrev m this
  let m := wr m nx (ofAddr pv)
  wr m (linkNextAddr pv) (ofAddr nx)

/-- `ListLink::link_before`: `prev = (*before).prev`, `(*this).prev = prev`,
`(*this).next = before`, `(*before).prev = this`, `(*prev).next = this`. -/
def linkBefore (m : σ) (this before : Addr) : σ :=
  let pv := linkPrev m before
  let m := wr m this (ofAddr pv)
  let m := wr m (linkNextAddr this) (ofAddr before)
  let m := wr m before (ofAddr this)
  wr m (linkNextAddr pv) (ofAddr this)

/-- The address standing for `Tree::small_free_list`'s sentinel (`IntrusiveList::head`), outside
every arena: arenas are page-aligned (`docs/memory-layer.md` §2) and non-null (`os::map`
returns a `NonNull`), so they start at `65536` or above. -/
def listHead : Addr := 8

/-- `IntrusiveList::head_ptr`: on the first touch (`(*head).prev` null), `(*head).prev = head`
and `(*head).next = head`. Returns the memory; the head is `listHead`. -/
def listHeadPtr (m : σ) : σ :=
  if linkPrev m listHead == null then
    let m := wr m listHead (ofAddr listHead)
    wr m (linkNextAddr listHead) (ofAddr listHead)
  else m

/-- `IntrusiveList::push_back`: `head_ptr()`, then `link_before(node_link, head)`. The link is
the node's address (`SmallFreeNode` is `#[repr(C)]` with the link first). -/
def pushBack (m : σ) (node : Addr) : σ :=
  let m := listHeadPtr m
  linkBefore m node listHead

/-- `list.rs` `unlink_node`: `ListLink::unlink(node_link)`. -/
def unlinkNode (m : σ) (node : Addr) : σ := linkUnlink m node

end Oris.Mem
