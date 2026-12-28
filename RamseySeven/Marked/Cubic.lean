import RamseySeven.Marked.Ordinary

/-! # Unbiased polynomial and affine costs -/

noncomputable section
namespace RamseySeven.Mark
open Comparison Sampling Catalogue Flags

def polynomial (t : Ticket) (X : Point) :=
  (t.b 144 : ℝ) + t.b 145 * X.d + t.b 146 * X.h +
  t.b 147 * X.d^2 + t.b 148 * X.h * X.d + t.b 149 * X.h^2 +
  t.b 151 * X.d^3 + t.b 152 * X.h * X.d^2 +
  t.b 153 * X.h^2 * X.d + t.b 154 * X.h^3

def beta (t : Ticket) (X : Point) :=
  (t.b 175 : ℝ) + ((t.b 176 : ℝ) - t.b 175) * X.a + t.b 150 * X.d

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}

def lone (b : Graph α) (x y z : α) := bit b x z * (1-bit b y z)

omit [Fintype α] in
theorem one_eq (b : Graph α) (x z : α) :
    (oneBit (b x z) : ℝ) = bit b x z := by simp [bit,oneBit]

theorem I_mean (p : α → ℝ) (b : Graph α) (x : α) :
    E p (bit b x) = degree (bit b) p x := rfl

theorem L_mean (p : α → ℝ) (b : Graph α) (x y : α) :
    E p (lone b x y) = (point p b x y).h := by
  rw [point_h]
  simp only [E,lone,mixed,mass,cross,pin,opp,mul_assoc]

omit [Fintype α] in
private theorem triple_value (t : Ticket) (b : Graph α) (x a y z w : α) :
    (cubic t.b (three (b x y) (b x z) (b x w)) (three (b a y) (b a z) (b a w)) : ℝ) =
    (t.b 144 : ℝ) + t.b 145 * bit b x y + t.b 146 * lone b x a y +
    t.b 147 * bit b x y * bit b x z + t.b 148 * lone b x a y * bit b x z +
    t.b 149 * lone b x a y * lone b x a z +
    t.b 151 * bit b x y * bit b x z * bit b x w +
    t.b 152 * lone b x a y * bit b x z * bit b x w +
    t.b 153 * lone b x a y * lone b x a z * bit b x w +
    t.b 154 * lone b x a y * lone b x a z * lone b x a w := by
  simp only [cubic,three_first,three_second,three_third,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast,Int.cast_one,one_eq,lone]
  ring

theorem double_eq (hp : Law p) (b : Graph α) (t : Ticket) (x a : α) :
    double p b t x a = polynomial t (point p b x a) := by
  simp only [double,trial,triple_value,E_add,E_const hp,E_mul,E_right,I_mean,L_mean]
  unfold polynomial
  unfold point
  ring

omit [Fintype α] in
theorem complement_bit (b : Graph α) (x z : α) :
    1 - (oneBit (b x z) : ℝ) = bit (inv b) x z := by
  rw [one_eq,bit_opp]
  rfl

theorem common_eq (p : α → ℝ) (b : Graph α) (x y : α) :
    E p (fun w => bit b x w * bit b y w) = common (bit b) p x y := by
  simp only [E,common,mass,both,pin,mul_assoc]

theorem charge_eq (hp : Law p) (b : Graph α) (t : Ticket) (j k : Nat) (y z : α) :
    E p (fun w => (charge t.b j k (edges b y z w) : ℝ)) =
      if j = 0 ∧ k = 0 then bit (inv b) y z * beta t (point p (inv b) y z) else 0 := by
  simp only [charge,edges,three_first,three_second,three_third,Bool.and_eq_true,Nat.beq_eq]
  by_cases h : j = 0 ∧ k = 0
  · cases l : b y z
    · have r : bit (inv b) y z = 1 := by simp [bit,inv,l]
      have oneBit_false : oneBit false = 0 := rfl
      simp only [h,oneBit_false,and_self,ite_true,r,one_mul,Int.cast_add,Int.cast_sub,
        Int.cast_mul,Int.cast_one,Int.cast_natCast,complement_bit,E_add,E_const hp]
      have a (c : ℝ) : E p (fun w => c * bit (inv b) y w * bit (inv b) z w) =
          c * common (bit (inv b)) p y z := by
        simp only [mul_assoc,E_mul,common_eq]
      rw [a,E_mul,I_mean]
      rfl
    · have r : bit (inv b) y z = 0 := by simp [bit,inv,l]
      simp [h,oneBit,r,E]
  simp [h,E]

end RamseySeven.Mark
