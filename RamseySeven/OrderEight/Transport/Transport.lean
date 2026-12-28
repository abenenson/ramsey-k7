import RamseySeven.OrderEight.Lookup.Column

/-! # Reindexing an entire conditional square

A change of order acts on the root and on each of the two extensions.
The same permutation of the list of selectors must work on both sides.
Two finite checks verify this without expanding all pairs of extensions.
-/

noncomputable section
namespace RamseySeven.Lookup
open Comparison.Cover

structure Move where
  root : Nat
  left : Nat
  right : Nat
  limit : Nat
  ids : Nat
  indices : Nat

def column (l : Layout) (j : Nat) :=
  Nat.mod (Nat.shiftRight l.maps (Nat.shiftLeft (Nat.mul 9 j) l.bits))
      (Nat.shiftLeft 1 (Nat.shiftLeft 9 l.bits))

def selector (l : Layout) (d i : Nat) :=
  field l.offsets 10 1023 (Nat.add i (start d))

def Move.mapId (m : Move) := field m.ids 10 1023
def Move.reindex (m : Move) (d i : Nat) := field m.indices 10 1023 (Nat.add i (start d))

def matchColumns (l : Layout) (m : Move) (j : Nat) :=
  every (fun x =>
    let i := remap (column l j) x
    let y := Gram.canon (column l) (m.mapId j)
    Nat.beq i (remap y (gather x m.left l.bits)) &&
    Nat.beq i (remap y (gather x m.right l.bits))) (2^l.bits)

def matchRows (l : Layout) (m : Move) (r : Nat) :=
  let d := select l r
  let e := select l (gather r m.root l.roots)
  Nat.beq (block d) (block e) &&
  every (fun i =>
    let j := m.reindex d i
    let id := selector l d i
    Nat.ble (Nat.add id 1) m.limit && Nat.ble (Nat.add j 1) (count e) &&
    Nat.beq (m.reindex e j) i && Nat.beq (selector l e j) (m.mapId id)) (count d) &&
  every (fun j =>
    let i := m.reindex e j
    Nat.ble (Nat.add i 1) (count d) && Nat.beq (m.reindex d i) j) (count e)

def Covariant (l : Layout) (m : Move) : Prop :=
  ∀ (fs : Family) (c : Channel) (r a b : Nat), r < 2^l.roots → a < 2^l.bits → b < 2^l.bits →
    correlation fs c l (select l r) a b =
    correlation fs c l (select l (gather r m.root l.roots))
      (gather a m.left l.bits) (gather b m.right l.bits)

theorem transport {l : Layout} {m : Move}
    (cols : ∀ j < m.limit, matchColumns l m j = true)
    (rows : ∀ r < 2^l.roots, matchRows l m r = true) : Covariant l m := by
  intro fs c r a b hr ha hb
  let d := select l r
  let e := select l (gather r m.root l.roots)
  have ok := rows r hr
  unfold matchRows at ok
  simp only [Bool.and_eq_true, Nat.beq_eq] at ok
  have f (i : Nat) (hi : i < count d) :
      selector l d i < m.limit ∧ m.reindex d i < count e ∧
      m.reindex e (m.reindex d i) = i ∧
      selector l e (m.reindex d i) = m.mapId (selector l d i) := by
    have h := every_spec ok.1.2 hi
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
  have g (j : Nat) (hj : j < count e) :
      m.reindex e j < count d ∧ m.reindex d (m.reindex e j) = j := by
    have h := every_spec ok.2 hj
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    exact ⟨h.1,h.2⟩
  apply Finset.sum_nbij' (m.reindex d) (m.reindex e)
  · exact fun i hi => Finset.mem_range.mpr (f i (Finset.mem_range.mp hi)).2.1
  · exact fun j hj => Finset.mem_range.mpr (g j (Finset.mem_range.mp hj)).1
  · exact fun i hi => (f i (Finset.mem_range.mp hi)).2.2.1
  · exact fun j hj => (g j (Finset.mem_range.mp hj)).2
  intro i hi
  obtain ⟨lt,_,_,eq⟩ := f i (Finset.mem_range.mp hi)
  have ca := every_spec (cols _ lt) ha
  have cb := every_spec (cols _ lt) hb
  simp only [Bool.and_eq_true,Nat.beq_eq] at ca cb
  change product fs c (block d) (remap (column l (selector l d i)) a)
    (remap (column l (selector l d i)) b) =
      product fs c (block e) (remap (column l (selector l e (m.reindex d i))) _)
        (remap (column l (selector l e (m.reindex d i))) _)
  rw [eq, show block d = block e from ok.1.1, ca.1, cb.2]
  rfl

end RamseySeven.Lookup
