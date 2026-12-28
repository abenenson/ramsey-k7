import RamseySeven.Marked.Ordinary

/-! # The three cancellations

In N₀ the skew term cancels by reversing the entire ordered pair.
Only the gap identity conditions on the first label. N₁ conditions on
the marked member. N₂ fixes the clique and outsider and averages over members.
-/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling

def skew (t : Ticket) (X : Point) :=
  X.d * X.e * (X.d-X.e) *
    ((t.b 239 : ℝ) + t.b 240 * X.a + t.b 241 * (X.d+X.e))

def N₀ (t : Ticket) (X : Point) :=
  skew t X + (t.b 242 : ℝ) * (X.d-1/2)^2 * X.gap

def trend (t : Ticket) (z : ℝ) :=
  (t.b 155 : ℝ) + t.b 156 * (z-1/2) + t.b 157 * (z-1/2)^2 + t.b 158 * (z-1/2)^3

def N₁ (t : Ticket) (i : Nat) (z : ℝ) (X : Point) :=
  ((i : ℝ) - z) * trend t z + (t.b 159 : ℝ) * (z-1/2) * X.gap

def N₂ (t : Ticket) (i j : Nat) (z : ℝ) :=
  (7*(i : ℝ) - j) * ((z-1/2)^3 *
    ((t.b (158+2*j) : ℝ) + t.b (159+2*j) * (z-1/2)))

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}

theorem skew_mean (p : α → ℝ) (hb : Symmetric b) (t : Ticket) :
    mean p b (skew t) = 0 := by
  have h := mean_rev p hb (skew t)
  have e (X : Point) : skew t X.reverse = (-1) * skew t X := by
    unfold skew Point.reverse
    ring
  simp only [e,mean_mul] at h
  linarith

theorem null_zero (hp : Law p) (hb : Symmetric b) (t : Ticket) :
    mean p b (N₀ t) = 0 := by
  have eq (x y : α) : ((pair p b x y).d-1/2)^2 = (degree (bit b) p x-1/2)^2 := by
    unfold pair point actual
    split
    · rfl
    simp only [bit_opp,deg_flip hp]
    ring
  unfold N₀
  rw [mean_add,skew_mean p hb,zero_add]
  simp only [mean,eq,E_mul,gap_zero hp hb,mul_zero,E_const hp]

theorem null_one (hp : Law p) (hb : Symmetric b) (t : Ticket) (x : α) :
    E p (fun y => N₁ t (oneBit (b x y)) (degree (bit b) p x) (pair p b x y)) = 0 := by
  simp only [N₁,E_add,E_right,E_sub,bit_mean,E_const hp,E_mul,gap_zero hp hb,
    sub_self,zero_mul,mul_zero,add_zero]

theorem null_two (p : α → ℝ) (b : Graph α) (t : Ticket) :
    clique b p (fun q : Member → α => E p fun y => N₂ t (oneBit (b (q 0) y))
      (size (mask b q y)) (degree (bit b) p y)) = 0 := by
  let F := fun (q : Member → α) (i : Member) y =>
    N₂ t (oneBit (b (q i) y)) (size (mask b q y)) (degree (bit b) p y)
  have eq (q : Member → α) (y : α) : ∑ i, F q i y = 0 := by
    simp only [F,N₂,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      size,mask,Nat.cast_sum]
    ring
  have h := choose_one p b (fun q i => E p (F q i)) (by
    intro q π
    simp only [F,size_perm,Function.comp_apply])
  have z (q : Member → α) : ∑ i, E p (F q i) = 0 := by
    rw [← E_sum]
    simp [eq,E]
  simp only [z,clique,draw,mul_zero,Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

end RamseySeven.Mark
