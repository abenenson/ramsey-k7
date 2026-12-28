import RamseySeven.OrderEight.Lookup.Lookup
import RamseySeven.Sampling.Flags

/-! # Soundness of table-driven sums

All column maps are allowed. The important restriction is that the same map
is applied to both extensions, with a choice depending only on the root.
-/

noncomputable section
namespace RamseySeven.Lookup
open Gram Batch Comparison.Flags

abbrev Factors := Nat → List Nat

/-- Every selected block has a carry-free biased representation. -/
def Valid (xs : Factors) : Prop := ∀ i < 256, ∃ w, Cells w (xs i) = true

def inner (l : Layout) (xs : Factors) (d a b : Nat) : ℤ :=
  ∑ i ∈ Finset.range (count d),
    let x := subst l (i + start d)
    exactDot (xs (block d)) (remap x a) (remap x b)

theorem block_lt (d : Nat) : block d < 256 :=
  Nat.lt_succ_of_le (Nat.and_le_left (n := 255) (m := d >>> 10))

private theorem plus_minus {xs : List Nat} {w : Nat} (ok : Cells w xs = true) (i j : Nat) :
    (plus xs i j : Int) - minus xs i j = exactDot xs i j := by
  have eq := cheap_eq ⟨w, xs, [(i,j,1)]⟩
  change ((plus xs i j * 1 + 0 : Nat) : Int) - ((minus xs i j * 1 + 0 : Nat) : Int) =
    (1 : Int) * evalSite xs i j + 0 at eq
  simpa only [mul_one, add_zero, one_mul, evalSite, decode ok] using eq

theorem over_eq (f : Nat → Nat) (n : Nat) :
    (over f n : ℤ) = ∑ i ∈ Finset.range n, (f i : ℤ) := by
  induction n with
  | zero => simp [over]
  | succ n ih =>
    change ((f n + over f n : ℕ) : ℤ) = _
    rw [Finset.sum_range_succ, Int.natCast_add, ih, add_comm]

theorem entries_eq (l : Layout) (xs : Factors) (v : Valid xs) (s : Split) (g : Nat) :
    (entries l s g (fun b => plus (xs b)) : ℤ) -
      entries l s g (fun b => minus (xs b)) =
      inner l xs (descriptor l g s) (gather g s.left l.bits) (gather g s.right l.bits) := by
  unfold entries inner
  simp only [over_eq, ← Finset.sum_sub_distrib]
  obtain ⟨w,h⟩ := v _ (block_lt (descriptor l g s))
  exact Finset.sum_congr rfl fun _ _ => plus_minus h _ _

theorem total_eq (l : Layout) (g : Nat) (f : Nat → Nat → Nat → Nat) :
    (total l g f : ℤ) = (l.splits.map fun s => (entries l s g f : ℤ)).sum := by
  unfold total
  generalize l.splits = ss
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    rw [List.map_cons, List.sum_cons]
    exact (Int.natCast_add _ _).trans (congrArg (_ + ·) ih)

/-- Signed weighted flag sum, as ordinary integer scalar products. -/
theorem amount_eq (l : Layout) (g : Nat) (xs : Factors) (v : Valid xs) :
    amount l g xs = (l.splits.map fun s =>
      inner l xs (descriptor l g s) (gather g s.left l.bits) (gather g s.right l.bits)).sum := by
  rw [amount,total_eq,total_eq]
  generalize l.splits = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_sub_add_comm, ih, entries_eq l xs v]

open Comparison

/-- Each Gram row contributes a square when the two tails are iid. -/
theorem gram_nonneg {I : Type} [Fintype I] (xs : List Nat) (p : I → ℝ) (f : I → Nat) :
    0 ≤ ∑ i, ∑ j, p i * p j * (exactDot xs (f i) (f j) : ℝ) := by
  induction xs with
  | nil => simp [exactDot]
  | cons x xs ih =>
    have h : 0 ≤ (∑ i, p i * (coeff x (f i) : ℝ)) ^ 2 := sq_nonneg _
    rw [sq, Finset.sum_mul] at h
    simp only [Finset.mul_sum] at h
    apply (add_nonneg h ih).trans
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_eq ?_
    simp only [exactDot, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
    ring

theorem inner_nonneg {I : Type} [Fintype I] (l : Layout) (xs : Factors) (d : Nat)
    (p : I → ℝ) (f : I → Nat) :
    0 ≤ ∑ i, ∑ j, p i * p j * (inner l xs d (f i) (f j) : ℝ) := by
  simp only [inner,Int.cast_sum,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (count d))]
  exact Finset.sum_nonneg fun k _ =>
    gram_nonneg _ p (fun i => remap (subst l (k + start d)) (f i))

end RamseySeven.Lookup
