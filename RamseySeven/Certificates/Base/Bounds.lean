import RamseySeven.OrderEight.Transfer
import RamseySeven.Sampling.Degree

/-! # Clique inequalities from a verified collection of host comparisons -/

noncomputable section
namespace RamseySeven
open Comparison Flags Cover Gram Lookup Sampling
open scoped Classical

variable {α : Type} [Fintype α] {b : Graph α} {p : α → ℝ}

/-- The price numerator is in thousandths, the scaled ordinate in hundredths. -/
def Priced (W : α → α → ℝ) (q d : Int) : Prop :=
  ∀ p, Law p → (d : ℝ) / 100 ≤ 10^8 * (K W p 5 + ((q : ℝ)/1000) * K (opp W) p 7)

def SexticBound (W : α → α → ℝ) : Prop :=
  ∀ p, Law p → (33123924116 : ℝ) / 10^7 ≤ 10^8 * mono W p 6

theorem average_ge {I : Type} [Fintype I] [DecidableEq I] (hp : Law p) (f : (I → α) → ℝ)
    (z : ℝ) (h : ∀ v, z ≤ f v) : z ≤ draw p f := by
  have a := draw_nonneg hp (fun v => f v - z) (fun v => sub_nonneg.mpr (h v))
  rw [draw_sub, draw_const hp] at a
  exact sub_nonneg.mp a

omit [Fintype α] in
theorem symmetric_inv (hb : Catalogue.Symmetric b) : Catalogue.Symmetric (Catalogue.inv b) :=
  fun i j => congrArg (!·) (hb i j)

private theorem hit5 (hb : Catalogue.Symmetric b) (hp : Law p) :
    draw p (fun v => hits sets5 (code (pull b v))) = 56 * K (Catalogue.bit b) p 5 := by
  have e := ready5.score hp hb
  change _ = ((56 : Nat) : ℝ) * _ at e
  norm_num only [Nat.cast_ofNat] at e
  exact e

private theorem hit6 (hb : Catalogue.Symmetric b) (hp : Law p) :
    draw p (fun v => hits sets6 (code (pull b v))) = 28 * K (Catalogue.bit b) p 6 := by
  have e := ready6.score hp hb
  change _ = ((28 : Nat) : ℝ) * _ at e
  norm_num only [Nat.cast_ofNat] at e
  exact e

private theorem hit7 (hb : Catalogue.Symmetric b) (hp : Law p) :
    draw p (fun v => hits sets7 (code (pull b v))) = 8 * K (Catalogue.bit b) p 7 := by
  have e := ready7.score hp hb
  change _ = ((8 : Nat) : ℝ) * _ at e
  norm_num only [Nat.cast_ofNat] at e
  exact e

omit [Fintype α] in
private theorem reflected_code (b : Graph α) (v : Fin 8 → α) :
    opposite (code (pull b v)) = code (pull (Catalogue.inv b) v) :=
  (code_inv _).symm

theorem from_price (hb : Catalogue.Symmetric b) {fs : Family} {c : Channel}
    {q d : Int} (ok : ∀ i < 6178, Quote fs c q d (mask i) ∧ Quote fs c q d (opposite (mask i))) :
    Priced (Catalogue.bit b) q d := by
  intro p hp
  have z := average_ge hp (fun v =>
    (720 * 10^22) * hits sets5 (code (pull b v)) +
    (5040 * 10^19 * (q : ℝ)) * hits sets7 (opposite (code (pull b v))) -
    loss fs c (code (pull b v))) (40320 * 10^12 * (d : ℝ))
    (fun v => pair_transfer (stable_quote fs c q d) ok (pull b v)
      (fun i j => hb (v i) (v j)))
  simp only [draw_sub,draw_add,draw_mul,reflected_code] at z
  rw [hit5 hb hp,
    hit7 (symmetric_inv hb) hp, Catalogue.bit_opp] at z
  have w : 0 ≤ draw p (fun v => loss fs c (code (pull b v))) := weight_nonneg hp hb _ _
  linarith only [z,w]

theorem from_sextic (hb : Catalogue.Symmetric b) {fs : Family} {c : Channel}
    (ok : ∀ i < 6178, Six fs c (mask i)) : SexticBound (Catalogue.bit b) := by
  intro p hp
  have z := average_ge hp (fun v =>
    (1440 * 10^24) * (hits sets6 (code (pull b v)) +
      hits sets6 (opposite (code (pull b v)))) -
    loss fs c (code (pull b v)) - loss fs c (opposite (code (pull b v))))
    (33123924116 * 40320 * 10^9)
    (fun v => pair_transfer (stable_six fs c) (fun i hi => ⟨ok i hi,(ok i hi).reverse⟩)
      (pull b v) (fun i j => hb (v i) (v j)))
  simp only [draw_sub,draw_add,draw_mul,reflected_code] at z
  rw [hit6 hb hp,
    hit6 (symmetric_inv hb) hp, Catalogue.bit_opp] at z
  have w : 0 ≤ draw p (fun v => loss fs c (code (pull b v))) := weight_nonneg hp hb _ _
  have u : 0 ≤ draw p (fun v => loss fs c (code (pull (Catalogue.inv b) v))) :=
    weight_nonneg hp (symmetric_inv hb) _ _
  unfold mono
  linarith only [z,w,u]

theorem price_pair {q d : Int} {fs : Family} {c : Channel} {j : Nat}
    (spec : ∀ g < 2^28, readLane (charge fs scheme g) j = weight fs c scheme g)
    (hb : Catalogue.Symmetric b)
    (ok : ∀ i < 6178,
      price (mask i) (charge fs scheme (mask i)) j q d = true ∧
      price (opposite (mask i)) (charge fs scheme (opposite (mask i))) j q d = true) :
    Priced (Catalogue.bit b) q d := by
  apply from_price (fs := fs) (c := c) hb
  intro i hi
  have ht : opposite (mask i) < 2^28 := Nat.xor_lt_two_pow (mask_lt _) (by decide)
  exact ⟨quote_of_price (spec _ (mask_lt _)) (ok i hi).1,
    quote_of_price (spec _ ht) (ok i hi).2⟩

namespace Base

theorem consequence (done : Segment test 0 6178) (hb : Catalogue.Symmetric b) :
    Priced (Catalogue.bit b) 2113 387499 ∧ Priced (Catalogue.bit b) 6000 956999 ∧
      SexticBound (Catalogue.bit b) := by
  have checks (i : Nat) (hi : i < 6178) : checkPair (mask i) = true := done i (Nat.zero_le _) hi
  simp only [checkPair,prices,Bool.and_eq_true] at checks
  refine ⟨price_pair (fs := lookup) (c := Tables.xs) (j := 0)
      (fun _ hg => (charge_spec _ hg).1) hb ?_,
    price_pair (fs := lookup) (c := Tables.ys) (j := 1)
      (fun _ hg => (charge_spec _ hg).2.1) hb ?_,
    from_sextic (fs := lookup) (c := Tables.zs) hb ?_⟩
  · exact fun i hi => ⟨(checks i hi).1.1.1,(checks i hi).1.2.1⟩
  · exact fun i hi => ⟨(checks i hi).1.1.2,(checks i hi).1.2.2⟩
  · intro i hi
    have ht : opposite (mask i) < 2^28 := Nat.xor_lt_two_pow (mask_lt _) (by decide)
    exact six_of_checks (charge_spec lookup (mask_lt i)).2.2 (charge_spec lookup ht).2.2
      (checks i hi).2

theorem degree_inputs (done : Segment test 0 6178) (hb : Catalogue.Symmetric b) :
    DegreeInputs (Catalogue.bit b) := by
  obtain ⟨h,_,g⟩ := consequence done hb
  constructor
  · intro p hp
    have a := h p hp
    norm_num at a
    linarith only [a,K_nn (Catalogue.bit_kernel hb) hp.1 5]
  intro p hp
  linarith only [g p hp]

end Base
end RamseySeven
