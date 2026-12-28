import RamseySeven.Marked.Overlaps

/-! # Tensor products of the two centred incidence vectors

After fixing the first outsider, the last two still have independent
identical laws. The product of the two overlaps is available as one
more conditional square. Even at fixed margins it is outside the span
of the old multipliers.
-/

noncomputable section
namespace RamseySeven.Mark.Tensor
open Finset
abbrev Hits := Finset Member

def centre (A Z : Hits) (i : Member) : ℝ :=
  (if i ∈ Z then 1 else 0) - ((A ∩ Z).card : ℝ) / A.card

/-- Centred overlap, with value zero for the empty class. -/
def D (A Z W : Hits) : ℝ :=
  ((A ∩ Z ∩ W).card : ℝ) - (A ∩ Z).card * ((A ∩ W).card : ℝ) / A.card

theorem dot (A Z W : Hits) :
    ∑ i ∈ A, centre A Z i * centre A W i = D A Z W := by
  have hit (U V : Hits) : ∑ i ∈ U, (if i ∈ V then (1:ℝ) else 0) = (U ∩ V).card := by
    rw [sum_boole]
    congr 1
  have both : ∑ i ∈ A, (if i ∈ Z then (1:ℝ) else 0) * (if i ∈ W then (1:ℝ) else 0) =
      ((A ∩ Z ∩ W).card : ℝ) := by
    rw [← hit (A ∩ Z) W,show A ∩ Z = A.filter (· ∈ Z) by ext; simp,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ Z <;> simp [h]
  rcases A.eq_empty_or_nonempty with rfl|h
  · simp [D]
  have pos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr h
  simp only [centre,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    nsmul_eq_mul,both,hit,D]
  field_simp
  ring

/-- Dot product on ordered pairs of coordinates. -/
theorem tensor_dot (A B Z W : Hits) :
    ∑ i ∈ A, ∑ j ∈ B, (centre A Z i * centre B Z j) * (centre A W i * centre B W j) =
      D A Z W * D B Z W := by
  rw [← dot,← dot,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

variable {α : Type} [Fintype α]

/-- The same multiplier on the two reports gives a sum of squares. -/
theorem squares (A B : Hits) (Z : α → Hits) (p f : α → ℝ) :
    ∑ z, p z * ∑ w, p w * (f z * f w * (D A (Z z) (Z w) * D B (Z z) (Z w))) =
      ∑ i ∈ A, ∑ j ∈ B, (∑ z, p z * f z * (centre A (Z z) i * centre B (Z z) j))^2 := by
  simp only [← tensor_dot,mul_sum]
  conv_lhs =>
    enter [2,z]
    rw [sum_comm]
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sq,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun w _ => by ring

theorem nonneg (A B : Hits) (Z : α → Hits) (p f : α → ℝ) :
    0 ≤ ∑ z, p z * ∑ w, p w * (f z * f w * (D A (Z z) (Z w) * D B (Z z) (Z w))) := by
  rw [squares]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

def A : Hits := {0,1,2}
def B : Hits := {3,4,5,6}
def Z : Hits := {0,3,4}
def W (i : Fin 2) (j : Fin 3) : Hits :=
  insert (if i = 0 then 1 else 0)
    (if j = 0 then {5,6} else if j = 1 then {3,5} else {3,4})

/-- All six pairs occur with the same two reports, for any fixed bits to y. -/
theorem margins : B = univ \ A ∧ A.card = 3 ∧ B.card = 4 ∧
    (A ∩ Z).card = 1 ∧ (B ∩ Z).card = 2 ∧ Z.card = 3 ∧
    ∀ i j, (A ∩ W i j).card = 1 ∧ (B ∩ W i j).card = 2 ∧ (W i j).card = 3 ∧
      (A ∩ Z ∩ W i j).card = i.val ∧ (B ∩ Z ∩ W i j).card = j.val ∧
      (Z ∩ W i j).card = i.val + j.val := by
  decide +kernel

/-- At fixed margins even arbitrary real coefficients on all four old
multipliers fail to reproduce the product. -/
theorem separation : ¬ ∃ c q a b : ℝ, ∀ i j,
    D A Z (W i j) * D B Z (W i j) =
      c + q * D univ Z (W i j) + a * D A Z (W i j) + b * D B Z (W i j) := by
  rintro ⟨c,q,a,b,h⟩
  obtain ⟨_,ha,hb,haz,hbz,hz,m⟩ := margins
  have rows (i : Fin 2) (j : Fin 3) := h i j
  have e (i : Fin 2) (j : Fin 3) :
      ((i.val : ℝ) - 1/3) * (j.val - 1) = c + q * (i.val + (j.val : ℝ) - 9/7) +
        a * (i.val - 1/3) + b * (j.val - 1) := by
    obtain ⟨x,y,z,u,v,w⟩ := m i j
    have t := rows i j
    simp only [D,x,y,z,u,v,w,ha,hb,haz,hbz,hz,univ_inter] at t
    norm_num [Member] at t
    exact t
  have h00 := e 0 0
  have h01 := e 0 1
  have h10 := e 1 0
  have h11 := e 1 1
  norm_num at h00 h01 h10 h11
  linarith only [h00,h01,h10,h11]

end RamseySeven.Mark.Tensor
