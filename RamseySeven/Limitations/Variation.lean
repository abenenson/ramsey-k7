module
public import RamseySeven.Sampling.Reduction
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Second variation at a weight minimum

Homogeneity lets us vary in any direction dominated by the support.
Subtracting the seventh power of the changing mass centres the test.
-/

@[expose] public noncomputable section
namespace RamseySeven.Variation
open Comparison Sampling Catalogue Filter Topology
variable {α : Type} [Fintype α] {W : α → α → ℝ} {p : α → ℝ}

def line (p v : α → ℝ) (t : ℝ) (i : α) := p i + t * v i

/-- Two ordered marked slots with signed masses v, followed by five ordinary slots. -/
def twoSlots (W : α → α → ℝ) (p v : α → ℝ) :=
  ∑ i, v i * ∑ j, pin W v i j * K W (pin W (pin W p i) j) 5

def first (W : α → α → ℝ) (p v : α → ℝ) (t : ℝ) :=
  (7:ℝ) * ∑ i, v i * K W (pin W (line p v t) i) 6

theorem first_eq (h : Sym W) (p v : α → ℝ) (t : ℝ) :
    HasDerivAt (fun u => K W (line p v u) 7) (first W p v t) t := by
  have d (i : α) : HasDerivAt (fun u => line p v (u+t) i) (v i) 0 := by
    simpa [line] using ((((hasDerivAt_id' (0:ℝ)).add_const t).mul_const (v i)).const_add (p i))
  have a := K_deriv h 6 (fun u => line p v (u+t)) v d
  have b := HasDerivAt.comp_sub_const t t (f := fun u => K W (line p v (u+t)) 7)
    (f' := first W p v t) (by norm_num [first] at a ⊢; exact a)
  simpa using b

theorem second_eq (h : Sym W) (p v : α → ℝ) :
    HasDerivAt (first W p v) (42 * twoSlots W p v) 0 := by
  have d (i j : α) : HasDerivAt (fun u => pin W (line p v u) i j) (pin W v i j) 0 := by
    simpa [line,pin] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (p j)).mul_const (W i j))
  have a := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i u => v i * K W (pin W (line p v u) i) 6)
    fun i _ => (K_deriv h 5 (fun u => pin W (line p v u) i) (pin W v i) (d i)).const_mul (v i)
  have z : line p v 0 = p := by ext; simp [line]
  convert a.const_mul 7 using 1
  · rfl
  rw [z]
  unfold twoSlots
  norm_num
  simp only [mul_left_comm (v _) (6:ℝ),← Finset.mul_sum]
  ring

private theorem necessary {F D : ℝ → ℝ} {a : ℝ}
    (m : IsLocalMin F 0) (d : ∀ t, HasDerivAt F (D t) t) (e : HasDerivAt D a 0) :
    0 ≤ a := by
  have eq : deriv F = D := funext fun t => (d t).deriv
  by_contra! h
  have k : deriv (deriv F) 0 < 0 := by rw [eq,e.deriv]; exact h
  have u := isLocalMax_of_deriv_deriv_neg k
    (by rw [eq]; exact m.hasDerivAt_eq_zero (d 0)) (d 0).continuousAt
  have c : F =ᶠ[𝓝 0] fun _ => F 0 := by
    filter_upwards [m,u] with x l r using le_antisymm r l
  rw [c.deriv.deriv_eq] at k
  simp at k

/-- Common-test covariance, multiplied by the probability of a marked clique. -/
def covariance (W : α → α → ℝ) (p f : α → ℝ) :=
  let v := fun i => p i * f i
  twoSlots W p v + twoSlots (opp W) p v - mono W p 7 * mass v ^ 2

theorem nonneg (h : Sym W) (hp : Law p)
    (hm : ∀ r, Law r → mono W p 7 ≤ mono W r 7) (f : α → ℝ) :
    0 ≤ covariance W p f := by
  let v := fun i => p i * f i
  let g := fun t : ℝ => 1 + t * mass v
  let C := mono W p 7
  let F := fun t => mono W (line p v t) 7 - g t ^ 7 * C
  let D := fun t => first W p v t + first (opp W) p v t - 7 * g t ^ 6 * mass v * C
  have z : line p v 0 = p := by ext; simp [line]
  have m : IsLocalMin F 0 := by
    have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < 1 + t * f i := by
      apply eventually_all.mpr
      intro i
      have cont : Continuous (fun t : ℝ => 1 + t * f i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact cont.continuousAt
        |>.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [ev] with t ht
    have nn (i) : 0 ≤ line p v t i := by
      convert mul_nonneg (hp.1 i) (ht i).le using 1
      unfold line v
      ring
    obtain ⟨r,hr,eq⟩ := normalized hp _ nn
    have E : mass (line p v t) = g t := by
      simp [mass,g,line,Finset.sum_add_distrib,← Finset.mul_sum,hp.2]
    have nn' : 0 ≤ mass (line p v t) := Finset.sum_nonneg fun i _ => nn i
    change F 0 ≤ F t
    simp only [F,z,show g 0 = 1 by simp [g],one_pow,one_mul,C,sub_self,sub_nonneg]
    rw [mono,mono,eq,eq,← mul_add,← E]
    exact mul_le_mul_of_nonneg_left (hm r hr) (pow_nonneg nn' _)
  have dg (t) : HasDerivAt g (mass v) t := by
    simpa [g] using (((hasDerivAt_id' t).mul_const (mass v)).const_add 1)
  have d (t) : HasDerivAt F (D t) t := by
    simpa [F,D,mono,Pi.sub_def,Pi.add_def] using
      ((first_eq h p v t).add (first_eq (opp_sym h) p v t)).sub
      (((dg t).pow 7).mul_const C)
  have e : HasDerivAt D (42 * covariance W p f) 0 := by
    convert ((second_eq h p v).add (second_eq (opp_sym h) p v)).sub
      (((((dg 0).pow 6).const_mul 7).mul_const (mass v)).mul_const C) using 1
    simp only [covariance,← show (fun i => p i * f i) = v from rfl,g,C]
    norm_num
    ring
  exact nonneg_of_mul_nonneg_right (necessary m d e) (by norm_num)

/-- At a fixed anchor take the signed common mass in the actual edge colour. -/
theorem anchor {b : α → α → Bool} (hb : Symmetric b) (hp : Law p)
    (hm : ∀ r, Law r → mono (bit b) p 7 ≤ mono (bit b) r 7) (s : α) :
    0 ≤ covariance (bit b) p (fun i =>
      if b s i then common (bit b) p s i else -common (bit (inv b)) p s i) :=
  nonneg (bit_kernel hb).symm hp hm _

end RamseySeven.Variation
