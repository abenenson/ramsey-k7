import RamseySeven.Marked.ScoreSound

/-! # Conditional squares in the marked experiment

Rows are independent features. Centring uses the sum of pairwise
differences identity, including on a cell of size zero or one.
-/

noncomputable section
namespace RamseySeven.Mark
open Finset

variable {α : Type} [Fintype α]
def Positive (F : α → α → ℤ) : Prop :=
  ∀ p : α → ℝ, 0 ≤ ∑ z, p z * ∑ w, p w * (F z w : ℝ)

namespace Positive
variable {F G : α → α → ℤ}

theorem add (h : Positive F) (g : Positive G) : Positive (fun z w => F z w + G z w) := by
  intro p
  simp only [Int.cast_add,mul_add,sum_add_distrib]
  exact add_nonneg (h p) (g p)

theorem const (k : ℤ) (hk : 0 ≤ k) : Positive (fun _ _ : α => k) := by
  intro p
  rw [← sum_mul,← sum_mul,← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) (by exact_mod_cast hk)

theorem scale (k : ℤ) (hk : 0 ≤ k) (h : Positive F) :
    Positive (fun z w => k * F z w) := by
  intro p
  convert mul_nonneg (show (0:ℝ) ≤ k by exact_mod_cast hk) (h p) using 1
  simp only [Int.cast_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem outer (h : Positive F) (f : α → ℤ) :
    Positive (fun z w => F z w * (f z * f w)) := by
  intro p
  convert h (fun i => p i * f i) using 1
  simp only [Int.cast_mul,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem gram (h : Positive F) (xs : List Nat) (f : α → Nat) :
    Positive (fun z w => F z w * kernel xs (f z) (f w)) := by
  induction xs with
  | nil =>
    have zero (i j : Nat) : kernel [] i j = 0 := rfl
    simp only [zero,mul_zero]
    exact const 0 le_rfl
  | cons a xs ih =>
    have cons (i j : Nat) : kernel (a :: xs) i j =
        signed a i * signed a j + kernel xs i j := rfl
    simp only [cons,mul_add]
    exact (h.outer (fun i => signed a (f i))).add ih

theorem sum {ι : Type} [Fintype ι] (g : ι → α → α → ℤ) (h : ∀ i, Positive (g i)) :
    Positive (fun z w => ∑ i, g i z w) := by
  intro p
  simp only [Int.cast_sum,mul_sum]
  conv_rhs => enter [2,z]; rw [sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun i _ => by simpa only [mul_sum] using h i p

end Positive

def size (u : Member → Nat) := ∑ i, u i
def count (u x : Member → Nat) := ∑ i, u i * x i
def intersect (u x y : Member → Nat) := ∑ i, u i * (x i * y i)

private theorem identity (u x y : Member → ℤ) :
    ∑ i, ∑ j, u i * u j * ((x i - x j) * (y i - y j)) =
    2 * ((∑ i, u i) * (∑ i, u i * (x i * y i)) -
      (∑ i, u i * x i) * (∑ i, u i * y i)) := by
  have expand (i j) :
      u i * u j * ((x i - x j) * (y i - y j)) =
      u i * (u j * (x j * y j)) + (u i * (x i * y i)) * u j -
      (u i * x i) * (u j * y j) - (u i * y i) * (u j * x j) := by ring
  simp only [expand,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  ring

theorem positive_scatter (u : Member → Nat) (x : α → Member → Nat) :
    Positive (fun z w => scatter (size u) (intersect u (x z) (x w))
      (count u (x z)) (count u (x w))) := by
  simp only [scatter,Int.subNatNat_eq_coe]
  apply Positive.scale _ (by positivity)
  let F : α → α → ℤ := fun z w => (size u : ℤ) * intersect u (x z) (x w) -
    (count u (x z) : ℤ) * count u (x w)
  have twice : Positive (fun z w => 2 * F z w) := by
    have e (z w) : 2 * F z w =
        ∑ i, ∑ j, (u i : ℤ) * u j *
          (((x z i : ℤ) - x z j) * ((x w i : ℤ) - x w j)) := by
      rw [identity]
      simp only [F,size,intersect,count,Nat.cast_sum,Nat.cast_mul]
    simp only [e]
    apply Positive.sum
    intro i
    apply Positive.sum
    intro j
    exact (Positive.const ((u i : ℤ) * u j) (by positivity)).outer
      (fun z => (x z i : ℤ) - x z j)
  intro p
  have h := twice p
  have eq : ∑ z, p z * ∑ w, p w * ((2 * F z w : ℤ) : ℝ) =
      2 * ∑ z, p z * ∑ w, p w * (F z w : ℝ) := by
    simp only [Int.cast_mul,Int.cast_ofNat,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [eq] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

end RamseySeven.Mark
