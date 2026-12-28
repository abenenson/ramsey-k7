-- Modified from jamesal1/ramsey_proofs
-- at 1f1bdfb46169602c71b3578d67855ac70e975eb0 (Apache-2.0). See NOTICE.
-- c89d/lean/Loss.lean
module
public import RamseySeven.Sampling.Sampling

/-! # Degree bounds from five-, six- and seven-clique estimates

The monotonicity and outsider argument adapt jamesal1's Loss.lean (Apache-2.0,
see NOTICE). We apply the outsider bound in both colours to force interior degrees.
-/

@[expose] public noncomputable section
namespace Comparison.Sampling

variable {α : Type} [Fintype α] {p q : α → ℝ} {W U : α → α → ℝ}

omit [Fintype α] in
@[simp] theorem opp_opp (W : α → α → ℝ) : opp (opp W) = W := by
  funext i j
  simp [opp]

theorem K_mono (w : Kernel W) (hp : ∀ i, 0 ≤ p i) (h : ∀ i, p i ≤ q i) (n : ℕ) :
    K W p n ≤ K W q n := by
  induction n generalizing p q with
  | zero => simp [K]
  | succ n ih =>
    rw [K,K]
    refine Finset.sum_le_sum fun i _ => mul_le_mul (h i) ?_
      (K_nn w (pin_nn w hp i) _) ((hp i).trans (h i))
    exact ih (pin_nn w hp i) fun j => mul_le_mul_of_nonneg_right (h j) (w.lo i j)

/-- Drop all but the first of the outsider's incidence requirements. -/
theorem restrict_first (w : Kernel W) (u : Kernel U) (hp : Law p) (s : α) (n : ℕ) :
    K U (pin W p s) (n+1) ≤ ∑ t, pin W p s t * K U (pin U p t) n := by
  rw [K]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (pin_nn w hp.1 s i)
  exact K_mono u (pin_nn u (pin_nn w hp.1 s) i)
    (fun j => mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp.1 j) (w.hi s j))
      (u.lo i j)) n

/-- Count a clique with an outsider by its first member. -/
theorem outsider (w : Kernel W) (u : Kernel U) (hp : Law p) (n : ℕ) :
    (∑ s, p s * (degree W p s * K W (pin W p s) n + K W (pin U p s) (n+1))) ≤
      K W p (n+1) + ∑ s, p s * ((degree W p s + degree U p s - 1) *
        K W (pin W p s) n) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    mul_le_mul_of_nonneg_left (restrict_first u w hp s n) (hp.1 s)
  simp only [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simp only [mul_add, Finset.sum_add_distrib]
  apply (add_le_add le_rfl h).trans
  rw [K, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  have e : (∑ j, p j * (pin U p j i * K W (pin W p i) n)) =
      p i * (degree U p i * K W (pin W p i) n) := by
    unfold degree mass
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pin
    rw [u.symm j i]
    ring
  rw [e]
  ring

/-- The two weaker estimates sufficient for the degree argument. -/
structure DegreeInputs (W : α → α → ℝ) : Prop where
  five : ∀ p, Law p → 1740 ≤ 10^8 * (K W p 5 + K (opp W) p 7)
  six : ∀ p, Law p → 3312 ≤ 10^8 * mono W p 6

private theorem tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    a^7 + 7*a^6*(x-a) ≤ x^7 := by
  have h : 0 ≤ (x-a)^2 *
      (x^5 + 2*a*x^4 + 3*a^2*x^3 + 4*a^3*x^2 + 5*a^4*x + 6*a^5) := by positivity
  linarith only [h]

private theorem tangent_bound {z : ℝ} (lo : 0 ≤ z) (hi : z ≤ 1) :
    36 ≤ 1740 * z^7 + 3312 * (1-z)^7 := by
  linarith only [lo, tangent lo (show (0:ℝ) ≤ 527/1000 by norm_num),
    tangent (sub_nonneg.mpr hi) (show (0:ℝ) ≤ 473/1000 by norm_num)]

private theorem local_bound (w : Kernel W) (hp : Law p) (h : DegreeInputs W) (s : α) :
    36 ≤ 10^8 * (degree W p s * K W (pin W p s) 5 + K (opp W) (pin W p s) 7 +
      (degree (opp W) p s * K (opp W) (pin (opp W) p s) 6 + K W (pin (opp W) p s) 6)) := by
  obtain ⟨r,hr,er⟩ := normalized hp _ (pin_nn w hp.1 s)
  obtain ⟨b,hb,eb⟩ := normalized hp _ (pin_nn w.flip hp.1 s)
  have z0 : 0 ≤ degree W p s := Finset.sum_nonneg fun i _ => pin_nn w hp.1 s i
  have z1 := (range w hp s s).2.2
  have y0 : 0 ≤ 1 - degree W p s := sub_nonneg.mpr z1
  have y1 : 1 - degree W p s ≤ 1 := sub_le_self _ z0
  change ∀ V k, K V (pin W p s) k = degree W p s ^ k * K V r k at er
  change ∀ V k, K V (pin (opp W) p s) k = degree (opp W) p s ^ k * K V b k at eb
  rw [er, er, eb, eb, deg_flip hp]
  have a := mul_le_mul_of_nonneg_left (h.five r hr) (pow_nonneg z0 7)
  have c := mul_le_mul_of_nonneg_left (h.six b hb) (pow_nonneg y0 7)
  unfold mono at c
  linarith only [a,c,tangent_bound z0 z1,
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one z0 z1 (show 6 ≤ 7 by decide))
      (K_nn w hr.1 5),
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one y0 y1 (show 6 ≤ 7 by decide))
      (K_nn w hb.1 6)]

/-- The intermediate asymmetric estimate, with the opposite clique of order seven. -/
theorem six_seven (w : Kernel W) (hp : Law p) (h : DegreeInputs W) :
    36 ≤ 10^8 * (K W p 6 + K (opp W) p 7) := by
  have a := outsider w w.flip hp 5
  have b := outsider w.flip w hp 6
  simp only [deg_flip hp, add_sub_cancel, sub_add_cancel, sub_self, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero] at a b
  have z := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (local_bound w hp h i) (hp.1 i)
  rw [← Finset.sum_mul, hp.2, one_mul] at z
  simp only [mul_add, Finset.sum_add_distrib] at a b z
  simp only [deg_flip hp, mul_left_comm (p _) ((10:ℝ)^8), ← Finset.mul_sum] at z
  linarith only [a,b,z]

/-- Stationarity at each atom of positive mass. -/
def Stationary (W : α → α → ℝ) (p : α → ℝ) : Prop :=
  ∀ i, 0 < p i → root W p 6 i = mono W p 7

theorem stationary_of_minimum (w : Kernel W) (hp : Law p)
    (hm : ∀ r, Law r → mono W p 7 ≤ mono W r 7) : Stationary W p :=
  fun i hi => mul_left_cancel₀ hi.ne' (stationarity w.symm 6 hp hm i)

theorem Stationary.flip (st : Stationary W p) : Stationary (opp W) p := by
  intro i hi
  simpa only [root, mono, opp_opp, add_comm] using st i hi

/-- A supported label of high degree would see too many monochromatic cliques. -/
theorem degree_lt (w : Kernel W) (hp : Law p) (h : DegreeInputs W)
    (st : Stationary W p) (small : 10^8 * mono W p 7 ≤ 251/100)
    {s : α} (hs : 0 < p s) : degree W p s < 47/64 := by
  by_contra! ge
  let d := degree W p s
  have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ) < 47/64) ge
  have E : K W (pin W p s) 6 ≤ mono W p 7 := by
    rw [← st s hs]
    exact le_add_of_nonneg_right (K_nn w.flip (pin_nn w.flip hp.1 s) _)
  have F : K (opp W) (pin W p s) 7 ≤ d * mono W p 7 := by
    apply (restrict_first w w.flip hp s 6).trans
    unfold d degree mass
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    rcases (hp.1 t).eq_or_lt with ht | ht
    · simp [pin, ← ht]
    apply mul_le_mul_of_nonneg_left _ (pin_nn w hp.1 s t)
    rw [← st t ht]
    exact le_add_of_nonneg_left (K_nn w (pin_nn w hp.1 t) _)
  obtain ⟨r,hr,er⟩ := normalized hp _ (pin_nn w hp.1 s)
  change ∀ V k, K V (pin W p s) k = d ^ k * K V r k at er
  rw [er] at E F
  have low := mul_le_mul_of_nonneg_left (six_seven w hr h) (pow_nonneg hd.le 7)
  have limit : 36 * d ^ 6 ≤ 2 * (10^8 * mono W p 7) := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [low, mul_le_mul_of_nonneg_left E hd.le, F]
  linarith only [small, limit, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47/64) ge 6]

/-- Interior degree interval used by the quartic and paired comparisons. -/
theorem degree_interval (w : Kernel W) (hp : Law p) (h : DegreeInputs W)
    (g : DegreeInputs (opp W)) (st : Stationary W p)
    (small : 10^8 * mono W p 7 ≤ 251/100) {s : α} (hs : 0 < p s) :
    17/64 < degree W p s ∧ degree W p s < 47/64 := by
  have small' : 10^8 * mono (opp W) p 7 ≤ 251/100 := by
    simpa only [mono,opp_opp,add_comm] using small
  have e := degree_lt w.flip hp g st.flip small' hs
  rw [deg_flip hp] at e
  exact ⟨by linarith only [e], degree_lt w hp h st small hs⟩

end Comparison.Sampling
