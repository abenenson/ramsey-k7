import RamseySeven.Marked.Cubic

/-! # Restricting an ordered clique by outsider misses -/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling
open scoped Classical

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α} {n : Nat}

def misses (b : Graph α) (y : α) (q : Fin n → α) := ∀ i, b y (q i) = false

theorem clique_exchange (b : Graph α) (u p : α → ℝ) (F : (Fin n → α) → α → ℝ) :
    clique b u (fun q => E p (F q)) = E p fun y => clique b u fun q => F q y := by
  simp only [clique,draw,E,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem restrict (b : Graph α) (u : α → ℝ) (y : α) (F : (Fin n → α) → ℝ) :
    clique b u (fun q => if misses b y q then F q else 0) =
      clique b (pin (opp (bit b)) u y) F := by
  unfold clique draw
  apply Finset.sum_congr rfl
  intro q _
  have e (i : Fin n) : pin (opp (bit b)) u y (q i) =
      if b y (q i) = false then u (q i) else 0 := by
    cases h : b y (q i) <;> simp [pin,opp,bit,h]
  simp only [e,Finset.prod_ite_zero,Finset.mem_univ,forall_const,misses]
  by_cases h : ∀ i, b y (q i) = false <;> simp [h]

omit [Fintype α] in
theorem none_iff (hb : Symmetric b) (q : Fin n → α) (y : α) :
    (∑ i, oneBit (b (q i) y)) = 0 ↔ misses b y q := by
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ,forall_const,misses]
  apply forall_congr'
  intro i
  rw [hb]
  cases b y (q i) <;> decide

omit [Fintype α] in
theorem miss_iff (hb : Symmetric b) (q : Member → α) (y : α) :
    size (mask b q y) = 0 ↔ misses b y q := none_iff hb q y

theorem complementary_cost (hp : Law p) (hb : Symmetric b) (t : Ticket) :
    clique b p (oppositeCost p b t) =
      E p fun y => E p fun z =>
        K (bit b) (both (bit (inv b)) p y z) 7 *
          (bit (inv b) y z * beta t (point p (inv b) y z)) := by
  unfold oppositeCost trial
  simp only [charge_eq hp,miss_iff hb,ite_and]
  rw [clique_exchange]
  congr 1
  funext y
  rw [clique_exchange]
  congr 1
  funext z
  rw [restrict,restrict,clique_const hb,bit_opp]
  rfl

theorem member_cost (hp : Law p) (hb : Symmetric b) (t : Ticket) :
    clique b p (fun q : Member → α => double p b t (q 0) (q 1)) =
      E p fun x => E p fun y => bit b x y *
        (K (bit b) (both (bit b) p x y) 5 * polynomial t (point p b x y)) := by
  rw [clique_succ hb]
  congr 1
  funext x
  rw [clique_succ hb]
  change E (pin (bit b) p x) (fun y => clique b (both (bit b) p x y)
    (fun _ : Fin 5 → α => double p b t x y)) = _
  simp only [clique_const hb,double_eq hp,E,pin,mul_assoc]

theorem H_eq (hp : Law p) (hb : Symmetric b) (t : Ticket) :
    H t p b = (E p fun x => E p fun y => bit b x y *
        (K (bit b) (both (bit b) p x y) 5 * polynomial t (point p b x y))) +
      E p fun x => E p fun y => K (bit b) (both (bit (inv b)) p x y) 7 *
        (bit (inv b) x y * beta t (point p (inv b) x y)) := by
  rw [H,complementary_cost hp hb,member_cost hp hb]

end RamseySeven.Mark
