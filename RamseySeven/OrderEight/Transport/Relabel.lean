import RamseySeven.OrderEight.Transport.Transport
import RamseySeven.OrderEight.Bits

/-! # Matching split summands under adjacent swaps -/

noncomputable section
namespace RamseySeven.Lookup
open Comparison Cover Flags

def fixed (p n : Nat) := every (fun i => Nat.beq (source p i) i) n

theorem fixed_gather {p n g : Nat} (h : fixed p n = true) (hg : g < 2^n) :
    gather g p n = g := by
  apply same_bits (gather_lt _ _ _) hg
  intro i hi
  rw [gather_bit _ _ hi, Nat.beq_eq.mp (every_spec h hi)]

theorem fixed_move {l : Layout} {m : Move}
    (h : (fixed m.root l.roots && fixed m.left l.bits && fixed m.right l.bits) = true) :
    Covariant l m := by
  intro fs c r a b hr ha hb
  simp only [Bool.and_eq_true] at h
  rw [fixed_gather h.1.1 hr, fixed_gather h.1.2 ha, fixed_gather h.2 hb]

def transpose (k i : Nat) :=
  if Nat.beq i k then Nat.add k 1 else if Nat.beq i (Nat.add k 1) then k else i

theorem transpose_eq (k : Fin 7) (i : Fin 8) :
    transpose k i = (Equiv.swap k.castSucc k.succ i).val := by
  revert k i
  decide +kernel

def corresponds (k i j : Nat) :=
  let u := transpose k (low i)
  let v := transpose k (high i)
  Nat.ble (Nat.add i 1) 28 && Nat.ble (Nat.add j 1) 28 &&
    ((Nat.beq u (low j) && Nat.beq v (high j)) ||
      (Nat.beq u (high j) && Nat.beq v (low j)))

theorem corresponds_bit {k : Fin 7} {i j : Nat} (h : corresponds k i j = true)
    {a : G 8} (ha : Simple a) :
    (code (pull a (Equiv.swap k.castSucc k.succ))).testBit i = (code a).testBit j := by
  simp only [corresponds,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,transpose_eq] at h
  rw [code_bit _ h.1.1, code_bit _ h.1.2,pull]
  rcases h.2 with ⟨x,y⟩ | ⟨x,y⟩
  · rw [Fin.ext x, Fin.ext y]
  rw [Fin.ext x, Fin.ext y, ha.1]

def links (k p q m n : Nat) :=
  every (fun i =>
    let j := source m i
    Nat.ble (Nat.add j 1) n && corresponds k (source p i) (source q j)) n

theorem links_spec {k : Fin 7} {p q m n : Nat} (h : links k p q m n = true)
    {a : G 8} (ha : Simple a) :
    gather (code (pull a (Equiv.swap k.castSucc k.succ))) p n =
      gather (gather (code a) q n) m n := by
  apply same_bits (gather_lt _ _ _) (gather_lt _ _ _)
  intro i hi
  have e := every_spec h hi
  simp only [Bool.and_eq_true,Nat.ble_eq] at e
  rw [gather_bit _ _ hi,gather_bit _ _ hi,gather_bit _ _ e.1]
  exact corresponds_bit e.2 ha

def exchange (s : Split) : Split := ⟨s.root,s.right,s.left⟩

def aligned (l : Layout) (k : Nat) (s t : Split) (m : Move) :=
  links k s.root t.root m.root l.roots &&
  links k s.left t.left m.left l.bits && links k s.right t.right m.right l.bits

theorem aligned_sum {l : Layout} {k : Fin 7} {s t : Split} {m : Move}
    (cov : Covariant l m) (h : aligned l k s t m = true)
    {a : G 8} (ha : Simple a) (fs : Family) (c : Channel) :
    localSum fs c l s (code (pull a (Equiv.swap k.castSucc k.succ))) =
      localSum fs c l t (code a) := by
  simp only [aligned,Bool.and_eq_true] at h
  unfold localSum descriptor
  rw [links_spec h.1.1 ha,links_spec h.1.2 ha,links_spec h.2 ha]
  exact (cov fs c _ _ _ (gather_lt _ _ _) (gather_lt _ _ _) (gather_lt _ _ _)).symm

/-- Each record gives the target index, a possible exchange of tails and a move. -/
def recordAt (w i : Nat) := field w 16 65535 i

def partner (w i : Nat) := Nat.land 511 (recordAt w i)

def checkSplit (p : Plan) (moves : Nat → Move) (w k i : Nat) :=
  let j := partner w i
  let t := p.split j
  let u := if bit (recordAt w i) 9 then exchange t else t
  Nat.ble (Nat.add j 1) p.size && Nat.beq (partner w j) i &&
    aligned p.layout k (p.split i) u (moves (Nat.shiftRight (recordAt w i) 10))

theorem preserves {p : Plan} {moves : Nat → Move} {hints : Nat → Nat}
    (cov : ∀ i, Covariant p.layout (moves i))
    (ok : ∀ k < 7, ∀ i < p.size, checkSplit p moves (hints k) k i = true)
    (fs : Family) (c : Channel) :
    Adjacent (fun a => subtotal fs c p (code a)) := by
  intro k a ha
  let w := hints k
  have h (i : Nat) (hi : i < p.size) := ok k k.isLt i hi
  simp only [checkSplit,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  have mem (i : Nat) (hi : i ∈ Finset.range p.size) :
      partner w i ∈ Finset.range p.size :=
    Finset.mem_range.mpr (h i (Finset.mem_range.mp hi)).1.1
  have inv (i : Nat) (hi : i ∈ Finset.range p.size) : partner w (partner w i) = i :=
    (h i (Finset.mem_range.mp hi)).1.2
  apply Finset.sum_nbij' (partner w) (partner w) mem mem inv inv
  intro i hi
  have e := aligned_sum (cov _) (h i (Finset.mem_range.mp hi)).2 ha fs c
  split at e
  · exact e.trans (correlation_symm _ _ _ _ _ _)
  exact e

end RamseySeven.Lookup
