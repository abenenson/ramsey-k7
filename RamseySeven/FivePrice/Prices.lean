import RamseySeven.Comparison.Prices

/-! # Piecewise linear bound for the 5 prices -/

noncomputable section
namespace RamseySeven.Mark.Frontier
open Comparison Flags Sampling Catalogue

def denominator : Nat := 220015913700

def lines : List Rate :=
  [(0,403482946251000),
   (101706091629813,355349443350000),
   (281629623949863,303986745000000),
   (815156760099363,215065555641750),
   (1968406841076863,99740547544000),
   (3564255601780863,0)]

theorem pays {α : Type} [Fintype α] {W : α → α → ℝ} (w : Kernel W)
    (p0 : Priced W 2113 387499)
    (p1 : Priced W 3503 611999)
    (p2 : Priced W 6000 956999)
    (p3 : Priced W 10000 1347999)
    (p4 : Priced W 16000 1619999) : Pays W denominator lines := by
  intro p hp X Y hx hy
  have h0 := p0 p hp
  have h1 := p1 p hp
  have h2 := p2 p hp
  have h3 := p3 p hp
  have h4 := p4 p hp
  norm_num at h0 h1 h2 h3 h4
  rcases le_total (1000*Y) (2113*X) with l0|u0
  · refine ⟨(0,403482946251000),by simp [lines],?_⟩
    norm_num [bill,denominator]
    linarith only [mul_le_mul_of_nonneg_left h0 hy,
      mul_nonneg (sub_nonneg.mpr l0) (K_nn w hp.1 5)]
  rcases le_total (1000*Y) (3503*X) with l1|u1
  · refine ⟨(101706091629813,355349443350000),by simp [lines],?_⟩
    norm_num [bill,denominator]
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr l1),
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr u0)]
  rcases le_total (1000*Y) (6000*X) with l2|u2
  · refine ⟨(281629623949863,303986745000000),by simp [lines],?_⟩
    norm_num [bill,denominator]
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr l2),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr u1)]
  rcases le_total (1000*Y) (10000*X) with l3|u3
  · refine ⟨(815156760099363,215065555641750),by simp [lines],?_⟩
    norm_num [bill,denominator]
    linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr l3),
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr u2)]
  rcases le_total (1000*Y) (16000*X) with l4|u4
  · refine ⟨(1968406841076863,99740547544000),by simp [lines],?_⟩
    norm_num [bill,denominator]
    linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr l4),
      mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr u3)]
  refine ⟨(3564255601780863,0),by simp [lines],?_⟩
  norm_num [bill,denominator]
  linarith only [mul_le_mul_of_nonneg_left h4 hx,
    mul_nonneg (sub_nonneg.mpr u4) (K_nn w.flip hp.1 7)]

end RamseySeven.Mark.Frontier
