import RamseySeven.Limitations.Variation

/-! # A stationary four-cycle with negative second variation -/

noncomputable section
namespace RamseySeven.Variation.Square
open Comparison Sampling Catalogue
set_option maxHeartbeats 1500000

abbrev V := Bool × Bool

/-- Red loops and cycle edges, blue opposite pairs. -/
def colour (i j : V) := i.1 == j.1 || i.2 == j.2

def fair (_ : V) : ℝ := 1/4
def alternating (i : V) : ℝ := if i.1 = i.2 then 1 else -1

theorem symmetric : Symmetric colour := by
  intro i j
  simp [colour, BEq.comm]

private theorem red (p : V → ℝ) (n : ℕ) :
    K (bit colour) p (n+1) =
      (p (true,true) + p (true,false))^(n+1) + (p (false,true) + p (false,false))^(n+1) +
      (p (true,true) + p (false,true))^(n+1) + (p (true,false) + p (false,false))^(n+1) -
      ∑ i, p i ^ (n+1) := by
  induction n generalizing p with
  | zero =>
    simp [K,Fintype.sum_prod_type]
    ring
  | succ n ih =>
    rw [K]
    simp only [ih,Fintype.sum_prod_type,Fintype.sum_bool]
    simp [pin,bit,colour]
    simp only [pow_succ _ (n+1)]
    ring

private theorem blue (p : V → ℝ) (n : ℕ) : K (opp (bit colour)) p (n+3) = 0 := by
  induction n generalizing p with
  | zero => norm_num [K,Fintype.sum_prod_type,Fintype.sum_bool,pin,opp,bit,colour]
  | succ n ih =>
    rw [K]
    simp only [ih,mul_zero,Finset.sum_const_zero]

/-- Four edge powers with the four double-counted singletons removed. -/
theorem formula (p : V → ℝ) :
    mono (bit colour) p 7 =
      (p (true,true) + p (true,false))^7 + (p (false,true) + p (false,false))^7 +
      (p (true,true) + p (false,true))^7 + (p (true,false) + p (false,false))^7 -
      ∑ i, p i ^ 7 := by
  rw [mono,blue p 4,add_zero]
  exact red p 6

theorem law : Law fair := by
  constructor
  · intro i; norm_num [fair]
  norm_num [fair,Fintype.sum_prod_type,Fintype.sum_bool]

theorem stationary : Stationary (bit colour) fair := by
  intro i _
  rw [root,blue _ 3,red _ 5,formula]
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [fair,Fintype.sum_prod_type,Fintype.sum_bool,pin,bit,colour]

/-- Alternating signs give a negative marked covariance at this stationary law. -/
theorem separates : covariance (bit colour) fair alternating < 0 := by
  unfold covariance twoSlots
  simp only [red _ 4,blue _ 2,formula]
  norm_num [fair,alternating,mass,Fintype.sum_prod_type,Fintype.sum_bool,pin,bit,colour]

/-- The alternating perturbation decreases the objective on both sides of zero. -/
theorem descent (t : ℝ) (ht : t ≠ 0) (lo : -1/4 ≤ t) (hi : t ≤ 1/4) :
    Law (line fair alternating t) ∧
    mono (bit colour) (line fair alternating t) 7 < mono (bit colour) fair 7 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    unfold line fair alternating
    split <;> linarith
  · simp [line,fair,alternating,Fintype.sum_prod_type]
    ring
  rw [formula,formula,← sub_pos]
  simp [line,fair,alternating,Fintype.sum_prod_type]
  ring_nf
  linarith only [sq_pos_of_ne_zero ht,show 0 ≤ t^4 by positivity,show 0 ≤ t^6 by positivity]

theorem not_minimal : ¬ ∀ p, Law p → mono (bit colour) fair 7 ≤ mono (bit colour) p 7 :=
  fun h => separates.not_ge (nonneg (bit_kernel symmetric).symm law h alternating)

end RamseySeven.Variation.Square
