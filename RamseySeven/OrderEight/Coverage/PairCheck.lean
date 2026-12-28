import RamseySeven.OrderEight.Coverage.Pairs
import RamseySeven.OrderEight.Coverage.Invariant
import RamseySeven.OrderEight.Coverage.Extensions.Extend3

/-! # Covering the representatives by complementary pairs -/

namespace Comparison.Cover
open Flags

def opposite (g : Nat) := Nat.xor g 268435455

def same (g b k : Nat) :=
  every (fun j => every (fun i =>
    let u := image 7 k i
    let v := image 7 k j
    !(u == v) && (bit g (index i j) == edge b u v)) j) 8

theorem same_spec {g b k : Nat} (h : same g b k = true) :
    ∃ σ : Equiv.Perm (Fin 8), graph 8 g = pull (graph 8 b) σ := by
  let f (i : Fin 8) : Fin 8 := ⟨image 7 k i, Nat.mod_lt _ (by decide)⟩
  have E (i j : Fin 8) (l : i < j) :
      f i ≠ f j ∧ graph 8 g i j = graph 8 b (f i) (f j) := by
    have a := every_spec (every_spec h j.isLt) (show i.val < j.val from l)
    simp only [Bool.and_eq_true, Nat.not_beq_eq_true_eq, beq_iff_eq] at a
    have ne : f i ≠ f j := fun e => a.1 (congrArg Fin.val e)
    refine ⟨ne, ?_⟩
    rw [graph,graph,bne_iff_ne.mpr ne, bne_iff_ne.mpr (ne_of_lt l), Bool.true_and, Bool.true_and]
    have hl : i.val ≤ j.val := l.le
    rw [edge, ite_eq_left (Nat.ble_eq.mpr hl)]
    exact a.2
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact ((E i j l).1 e).elim
    · exact l
    · exact ((E j i l).1 e.symm).elim
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  funext i j
  change _ = graph 8 b (f i) (f j)
  rcases lt_trichotomy i j with l|rfl|l
  · exact (E i j l).2
  · rw [(simple _ _).2, (simple _ _).2]
  rw [(simple _ _).1, (simple _ b).1]
  exact (E j i l).2

noncomputable def pairTest (i : Nat) :=
  let k := Nat.mod (Nat.shiftRight pairing (Nat.mul i 40)) 1099511627776
  let j := Nat.shiftRight k 25
  let b := pairs.atIndex j
  Nat.ble (Nat.add j 1) pairs.size &&
    same (deck8.atIndex i) (if bit k 24 then opposite b else b) k

def Span (f : Nat → Bool) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → f i = true

namespace Span
variable {f : Nat → Bool} {a b c : Nat}

theorem join (h : Span f a b) (g : Span f b c) : Span f a c := by
  intro i hi hj
  rcases Nat.lt_or_ge i b with l|l
  · exact h i hi l
  exact g i l hj

theorem check (h : every (fun i => f (Nat.add a i)) (Nat.sub b a) = true) :
    Span f a b := by
  intro i hi hj
  have e : f (a + (i-a)) = true := every_spec h (show i-a < b-a by omega)
  rwa [Nat.add_sub_of_le hi] at e

theorem unit (h : f a = true) : Span f a (a+1) := by
  intro i hi hj
  rwa [show i = a by omega]

end Span

theorem paired (hp : Span pairTest 0 deck8.size) {P : G 8 → Prop}
    (inv : Adjacent P) (ok : ∀ i < pairs.size,
      P (graph 8 (pairs.atIndex i)) ∧ P (graph 8 (opposite (pairs.atIndex i))))
    (a : G 8) (ha : Simple a) : P a := by
  refine all_of_deck cover8 inv ?_ a ha
  intro i hi
  have h := hp i (Nat.zero_le _) hi
  simp only [pairTest, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨σ,e⟩ := same_spec h.2
  rw [e, inv.invariant σ _ (simple _ _)]
  split
  · exact (ok _ h.1).2
  · exact (ok _ h.1).1

end Comparison.Cover
