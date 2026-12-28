import RamseySeven.Marked.Bonus
import RamseySeven.Certificates.Base.Bounds

/-! # Price interpolation and normalization

At the far right the horizontal piece is available even when the
first cost vanishes. Normalizing either sublaw also permits mass zero.
-/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling

abbrev Rate := Nat × Nat

def bill (n : Nat) (r : Rate) (X Y : ℝ) := (r.1 * X + r.2 * Y) / (n : ℝ)

variable {α : Type} [Fintype α]

def Pays (W : α → α → ℝ) (n : Nat) (rates : List Rate) : Prop :=
  ∀ p, Law p → ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → ∃ r ∈ rates,
    bill n r X Y ≤ 10^8 * (X * K W p 5 + Y * K (opp W) p 7)

namespace Short

def denominator : Nat := 821323100
def lines : List Rate :=
  [(0,1506208613000),(639932853769,1203353500000),(7860053853769,0)]

theorem pays {W : α → α → ℝ} (w : Kernel W) (a : Priced W 2113 387499)
    (b : Priced W 6000 956999) : Pays W denominator lines := by
  intro p hp X Y hx hy
  have l := a p hp
  have u := b p hp
  norm_num at l u
  rcases le_total (1000*Y) (2113*X) with h|h
  · refine ⟨(0,1506208613000),by simp [lines],?_⟩
    norm_num [bill,denominator]
    linarith only [mul_le_mul_of_nonneg_left l hy,
      mul_nonneg (sub_nonneg.mpr h) (K_nn w hp.1 5)]
  rcases le_total Y (6*X) with k|k
  · refine ⟨(639932853769,1203353500000),by simp [lines],?_⟩
    norm_num [bill,denominator]
    linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr k),
      mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)]
  refine ⟨(7860053853769,0),by simp [lines],?_⟩
  norm_num [bill,denominator]
  linarith only [mul_le_mul_of_nonneg_left u hx,
    mul_nonneg (sub_nonneg.mpr k) (K_nn w.flip hp.1 7)]

end Short

def Allowed (X : Point) := Inside X.d ∧ 0 ≤ X.a ∧ X.a ≤ X.d

def Signs (t : Ticket) : Prop := ∀ X, Allowed X →
  0 ≤ weight t X ∧ 0 ≤ polynomial t X ∧ 0 ≤ beta t X

def floorCost (t : Ticket) (n : Nat) (r : Rate) (X : Point) :=
  33123924116 / 10^7 * X.h^6 * weight t X +
  X.a^5 * bill n r (polynomial t X) (X.a^2 * beta t X)

variable {p : α → ℝ} {b : Graph α}

theorem allowed (hp : Law p) (hb : Symmetric b) (reg : Regular p b)
    {x : α} (hx : 0 < p x) (y : α) : Allowed (point p b x y) := by
  obtain ⟨a,h,_⟩ := Sampling.range (bit_kernel hb) hp x y
  refine ⟨reg x hx,a,?_⟩
  exact sub_nonneg.mp ((point_h p b x y).symm ▸ h : 0 ≤ (point p b x y).h)

theorem floor_nonneg {t : Ticket} (sg : Signs t) (n : Nat) (r : Rate)
    (X : Point) (h : Allowed X) : 0 ≤ floorCost t n r X := by
  obtain ⟨u,v,w⟩ := sg _ h
  have ha := h.2.1
  unfold floorCost bill
  positivity

theorem floor_le {t : Ticket} (sg : Signs t) {n : Nat} {rates : List Rate}
    (hp : Law p) (hb : Symmetric b) (reg : Regular p b)
    (pay : Pays (bit b) n rates) (sx : SexticBound (bit b))
    {x : α} (hx : 0 < p x) (y : α) :
    ∃ r ∈ rates, floorCost t n r (point p b x y) ≤ 10^8 * revenue t p b x y := by
  let W := bit b
  let X := point p b x y
  have w := bit_kernel hb
  have hX := allowed hp hb reg hx y
  obtain ⟨g,u,v⟩ := sg X hX
  have ha : 0 ≤ X.a := hX.2.1
  obtain ⟨s,hs,sc⟩ := normalized hp (cross W p x y) (pin_nn w.flip (pin_nn w hp.1 x) y)
  obtain ⟨a,ah,ac⟩ := normalized hp (both W p x y) (pin_nn w (pin_nn w hp.1 x) y)
  obtain ⟨r,hr,h⟩ := pay a ah (polynomial t X) (X.a^2 * beta t X) u
    (mul_nonneg (sq_nonneg _) v)
  refine ⟨r,hr,?_⟩
  have st := mul_le_mul_of_nonneg_right (sx s hs) (mul_nonneg (pow_nonneg
    (show 0 ≤ X.h from sub_nonneg.mpr hX.2.2) 6) g)
  have ct := mul_le_mul_of_nonneg_left h (pow_nonneg ha 5)
  have m : mass (cross W p x y) = X.h := (point_h _ _ _ _).symm
  have m' : mass (both W p x y) = X.a := rfl
  unfold floorCost revenue sameFive otherSeven mono
  rw [sc _ 6,sc _ 6,m,ac _ 5,ac _ 7,m']
  unfold mono at st
  change 33123924116 / 10^7 * X.h^6 * weight t X +
    X.a^5 * bill n r (polynomial t X) (X.a^2 * beta t X) ≤ _
  change (33123924116 : ℝ) / 10^7 * (X.h^6 * weight t X) ≤ _ at st
  dsimp only [W,X] at st ct ⊢
  linarith only [st,ct]

end RamseySeven.Mark
