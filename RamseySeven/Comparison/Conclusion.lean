import RamseySeven.Comparison.Twins
import RamseySeven.Sampling.Reduction

/-! # From the two polynomial checks to a stationary exclusion -/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}
  {t : Ticket} {n : Nat} {rates : List Rate} {c : ℝ}

theorem focus_nn (hp : Law p) (hb : Symmetric b) (reg : Regular p b)
    (q : market b n rates) (sg : Signs t) : 0 ≤ focus p b (revenue t p b) := by
  apply Finset.sum_nonneg
  intro x _
  rcases (hp.1 x).eq_or_lt with h|h
  · simp [← h]
  apply mul_nonneg h.le
  apply Finset.sum_nonneg
  intro y _
  obtain ⟨r,_,hr⟩ := floor_le sg hp hb reg q.1 q.2 h y
  have l := (floor_nonneg sg n r _ (allowed hp hb reg h y)).trans hr
  exact mul_nonneg (hp.1 _) (mul_nonneg ((bit_kernel hb).lo _ _)
    (nonneg_of_mul_nonneg_right l (by norm_num)))

theorem offset_mean (hp : Law p) (hb : Symmetric b) (t : Ticket) :
    mean p b (offset t) = (t.b 236 : ℝ) - mean p b (moments t) := by
  unfold offset
  rw [mean_sub,mean_sub,mean_mul,mean_n hp hb,mean_const hp,mul_zero,sub_zero]

theorem focus_eq (t : Ticket) (c : ℝ) (p : α → ℝ) (b : Graph α) :
    focus p b (tally t c p b) = 10^8 * focus p b (revenue t p b) +
      c * focus p b (fun x y => offset t (point p b x y)) := by
  unfold tally
  rw [focus_add]
  have e (u : ℝ) (f : α → α → ℝ) :
      focus p b (fun x y => u * f x y) = u * focus p b f := by
    simp only [focus,E,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e,e]

theorem contradict_small (hp : Law p) (hb : Symmetric b) (reg : Regular p b)
    (st : Stationary (bit b) p) (q : market b n rates) (q' : market (inv b) n rates)
    (mk : Marked t) (qt : Quartic t) (sg : Signs t) (ok : Twins t n rates c)
    (small : 10^8 * mono (bit b) p 7 ≤ c) : False := by
  have h := moment_bound hp hb reg st qt mk
  rw [split_costs t hp hb] at h
  have a := focus_nn hp hb reg q sg
  have d := focus_nn hp (flip_sym hb) (regular_flip hp reg) q' sg
  have e : 0 ≤ mean p b (moments t) - (t.b 236 : ℝ) := by
    apply nonneg_of_mul_nonneg_right _ (mono_pos (bit_kernel hb) hp 7)
    rw [mul_sub]
    linarith only [a,d,h]
  have pos := focus_tally hp hb reg q q' sg ok
  rw [focus_eq,focus_eq,add_add_add_comm,← mul_add,← mul_add,
    focus_pair p b (offset t),offset_mean hp hb] at pos
  linarith only [pos,h,mul_le_mul_of_nonneg_right small e]

theorem conclusion (done : Segment Base.test 0 6178)
    (q : ∀ {m : Nat} {b : Graph (Fin m)}, Symmetric b → market b n rates)
    (mk : Marked t) (qt : Quartic t) (sg : Signs t) (ok : Twins t n rates c)
    (hc : c ≤ 251/100) : Exclusion (c/10^8) := by
  intro m b hb p hp st small
  have h : 10^8 * mono (bit b) p 7 ≤ c := by linarith
  have hi := Base.degree_inputs done (flip_sym hb)
  rw [bit_opp] at hi
  have reg : Regular p b := by
    intro x hx
    have d := degree_interval (bit_kernel hb) hp (Base.degree_inputs done hb) hi st (h.trans hc) hx
    exact ⟨d.1.le,d.2.le⟩
  exact contradict_small hp hb reg st (q hb) (q (flip_sym hb)) mk qt sg ok h

end RamseySeven.Mark
