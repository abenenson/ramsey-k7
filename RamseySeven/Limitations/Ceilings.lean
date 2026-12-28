import RamseySeven.Comparison.Bernstein.PriceForms
import RamseySeven.FivePrice.Ticket
import RamseySeven.TwoPrice.Ticket
import RamseySeven.FivePrice.Prices

/-! # Equal-degree obstructions for the fixed weights

The listed chords give necessary conditions on the two pointwise tests.
No claim of sufficiency or upper bound on Ramsey multiplicity is involved.
-/

noncomputable section
namespace RamseySeven.Mark
open Poly Grid
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Equal degrees and independent incidence bits. -/
def centre : Point := ⟨1/2,1/2,1/4⟩

private def rawCentre (t : Ticket) : ℤ × ℤ × ℤ × ℤ :=
  let d := lit 32
  let a := lit 16
  ((quart t 220 (lit 64) d a).calcZ 0 0 0,
   (pay3 t d a).calcZ 0 0 0, (affine t d a).calcZ 0 0 0, (off t d a a).calcZ 0 0 0)

private theorem readCentre (t : Ticket) (g p b o : ℤ)
    (h : rawCentre t = (g * (328125 * 64^4 / 2),
      p * (328125 * 64^3 / 2),b * (328125 * 64 / 2),o * (328125 * 64^4 / 2))) :
    weight t centre = g * (328125 / 2 : ℝ) ∧ polynomial t centre = p * (328125 / 2 : ℝ) ∧
    beta t centre = b * (328125 / 2 : ℝ) ∧ offset t centre = o * (328125 / 2 : ℝ) := by
  have hu : (lit 64).val 0 0 0 = 64 := by simp
  have hd : (lit 32).val 0 0 0 = 64 * centre.d := by norm_num [centre]
  have hh : (lit 16).val 0 0 0 = 64 * centre.h := by norm_num [Point.h,centre]
  have ha : (lit 16).val 0 0 0 = 64 * centre.a := by norm_num [centre]
  simp only [rawCentre,Prod.mk.injEq] at h
  obtain ⟨u,v,w,x⟩ := h
  have cast (e : Expr) (m : ℤ) (he : e.calcZ 0 0 0 = m) : e.val 0 0 0 = m := by
    simpa only [Int.cast_zero,he] using (e.realZ 0 0 0).symm
  have G := cast _ _ u
  have P := cast _ _ v
  have B := cast _ _ w
  have O := cast _ _ x
  rw [quart_eq t 220 hu hd hh] at G
  rw [pay3_eq t hd hh] at P
  rw [affine_eq t hd ha] at B
  rw [off_eq t hd ha hh] at O
  unfold weight
  norm_num at G P B O
  exact ⟨by linarith only [G],by linarith only [P],by linarith only [B],by linarith only [O]⟩

/-- Both halves of the comparison together, in the paper's units. -/
def gap (t : Ticket) (n : ℕ) (r : Rate) (c : ℝ) :=
  (phi t n c r centre + phi t n c r centre) / (420 * 10^14)

private theorem positive {t : Ticket} {n : ℕ} {rs : List Rate} {c : ℝ}
    (h : Twins t n rs c) (r : Rate) (hr : r ∈ rs) : 0 < gap t n r c := by
  have a : Allowed centre := by norm_num [Allowed,Inside,centre]
  exact div_pos (h centre centre a a le_rfl (by norm_num [centre]) r hr r hr) (by norm_num)

namespace Frontier

private theorem values :
    weight ticket centre = (646784574828 : ℤ) * (328125 / 2 : ℝ) ∧
    polynomial ticket centre = (12979929328 : ℤ) * (328125 / 2 : ℝ) ∧
    beta ticket centre = (500567153728 : ℤ) * (328125 / 2 : ℝ) ∧
    offset ticket centre = (-230941847060 : ℤ) * (328125 / 2 : ℝ) :=
  readCentre ticket 646784574828 12979929328 500567153728 (-230941847060) (by decide +kernel)

/-- Exact ceiling from the chord between 2.113 and 3.503. -/
theorem ceiling {c : ℝ} (ok : Twins ticket denominator lines c) :
    c < 205765399247789503295917 / 82178346857830400000000 := by
  have h := positive ok (101706091629813,355349443350000) (by decide)
  obtain ⟨g,p,b,o⟩ := values
  simp only [gap,phi,floorCost,g,p,b,o] at h
  norm_num [bill,denominator,Point.h,centre] at h
  linarith only [h]

/-- Keep the two outer lines and both chords above six, replacing
only the two chords incident to 3.503. Use a common denominator. -/
def reducedLines : List Rate :=
  let scaleBy := fun (k : ℕ) (r : Rate) => (r.1*k,r.2*k)
  scaleBy Short.denominator lines.head! ::
    scaleBy denominator Short.lines[1]! :: (lines.drop 3).map (scaleBy Short.denominator)

/-- The merged chord alone already makes the comparison negative. -/
theorem deletion :
    ∃ r ∈ reducedLines, gap ticket (denominator * Short.denominator) r
      (2503450279 / 10^9) < -18124/10^7 := by
  refine ⟨(639932853769 * denominator,1203353500000 * denominator),by decide,?_⟩
  obtain ⟨g,p,b,o⟩ := values
  simp only [gap,phi,floorCost,g,p,b,o]
  norm_num [bill,denominator,Short.denominator,Point.h,centre]

theorem deletion_fails :
    ¬ Twins ticket (denominator * Short.denominator) reducedLines (2503450279 / 10^9) := by
  obtain ⟨r,hr,h⟩ := deletion
  intro ok
  exact (positive ok r hr).not_ge (h.trans (by norm_num)).le

end Frontier

/-- Exact ceiling from the chord between 2.113 and 6. -/
theorem Short.ceiling {c : ℝ} (ok : Twins Short.ticket Short.denominator Short.lines c) :
    c < 11356796333005348128030957 / 4556640643962567680000000 := by
  have h := positive ok (639932853769,1203353500000) (by decide)
  obtain ⟨g,p,b,o⟩ := readCentre Short.ticket 633974890318 14856043080
    521770308992 (-228960348797) (by decide +kernel)
  simp only [gap,phi,floorCost,g,p,b,o] at h
  norm_num [bill,Short.denominator,Point.h,centre] at h
  linarith only [h]

end RamseySeven.Mark
