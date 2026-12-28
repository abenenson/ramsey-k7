import RamseySeven.Marked.Contexts.Scene

/-! # Finite weighted draws, with and without a prescribed clique -/

noncomputable section
namespace RamseySeven.Mark
open Comparison Sampling Flags Catalogue
open scoped Classical

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α} {n : Nat}

def E (p : α → ℝ) (f : α → ℝ) : ℝ := ∑ i, p i * f i

theorem E_mono (hp : Law p) {f g : α → ℝ} (h : ∀ x, 0 < p x → f x ≤ g x) : E p f ≤ E p g := by
  apply Finset.sum_le_sum
  intro x _
  rcases (hp.1 x).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h x e) e.le

theorem E_eq (hp : Law p) {f g : α → ℝ} (h : ∀ x, 0 < p x → f x = g x) : E p f = E p g :=
  le_antisymm (E_mono hp fun x hx => (h x hx).le) (E_mono hp fun x hx => (h x hx).ge)

theorem E_const (hp : Law p) (a : ℝ) : E p (fun _ => a) = a := by
  rw [E,← Finset.sum_mul,hp.2,one_mul]

theorem E_add (p : α → ℝ) (f g : α → ℝ) :
    E p (fun i => f i + g i) = E p f + E p g := by
  simp only [E,mul_add,Finset.sum_add_distrib]

theorem E_sub (p : α → ℝ) (f g : α → ℝ) :
    E p (fun i => f i - g i) = E p f - E p g := by
  simp only [E,mul_sub,Finset.sum_sub_distrib]

theorem E_mul (p : α → ℝ) (a : ℝ) (f : α → ℝ) :
    E p (fun i => a * f i) = a * E p f := by
  simp only [E,Finset.mul_sum,mul_left_comm a]

theorem E_right (p : α → ℝ) (a : ℝ) (f : α → ℝ) :
    E p (fun i => f i * a) = E p f * a := by
  simp only [E,Finset.sum_mul,mul_assoc]

theorem E_swap (p : α → ℝ) (f : α → α → ℝ) :
    E p (fun i => E p (f i)) = E p (fun j => E p fun i => f i j) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem E_sum {ι : Type} (p : α → ℝ) (s : Finset ι) (f : ι → α → ℝ) :
    E p (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, E p (f j) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]

abbrev cons (x : α) (v : Fin n → α) : Fin (n+1) → α :=
  Fin.cons (α := fun _ => α) x v

theorem draw_succ (p : α → ℝ) (F : (Fin (n+1) → α) → ℝ) :
    draw p F = E p fun x => draw p (fun v => F (cons x v)) := by
  unfold draw E
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (∏ i, p (cons x v i)) * F (cons x v) = _
  simp [cons,Fin.prod_univ_succ,mul_assoc]

theorem draw_triple (p : α → ℝ) (f : (Outer → α) → ℝ) :
    draw p f = E p fun y => E p fun z => E p fun w => f ![y,z,w] := by
  simp only [draw_succ]
  simp [draw]
  rfl

def clique (b : Graph α) (p : α → ℝ) (F : (Fin n → α) → ℝ) :=
  draw p fun q => yes (full b q) * F q

theorem clique_const (hb : Symmetric b) (p : α → ℝ) (a : ℝ) :
    clique b p (fun _ : Fin n → α => a) = K (bit b) p n * a := by
  rw [K_iid hb,Finset.sum_mul]
  unfold clique draw
  exact Finset.sum_congr rfl fun q _ => by by_cases h : full b q <;> simp [yes,h]

theorem clique_succ (hb : Symmetric b) (p : α → ℝ) (F : (Fin (n+1) → α) → ℝ) :
    clique b p F = E p fun x => clique b (pin (bit b) p x) fun v => F (cons x v) := by
  unfold clique
  rw [draw_succ]
  congr 1
  funext x
  unfold draw
  refine Finset.sum_congr rfl fun v _ => ?_
  have eq (i : Fin n) : pin (bit b) p x (v i) = if b x (v i) then p (v i) else 0 := by
    simp [pin,bit]
  simp only [yes,cons,full_cons hb,eq,Finset.prod_ite_zero,Finset.mem_univ,forall_const]
  by_cases h : ∀ i, b x (v i) = true <;> simp [h]

theorem clique_perm (b : Graph α) (p : α → ℝ) (F : (Fin n → α) → ℝ)
    (π : Equiv.Perm (Fin n)) : clique b p (fun q => F (q ∘ π)) = clique b p F := by
  unfold clique
  rw [← reindex p π (fun q => yes (full b q) * F q)]
  congr 1
  funext q
  have e : full b (q ∘ π) ↔ full b q := by
    constructor
    · intro h i j ne
      obtain ⟨x,rfl⟩ := π.surjective i
      obtain ⟨y,rfl⟩ := π.surjective j
      exact h x y (fun l => ne (congrArg π l))
    exact fun h i j ne => h _ _ (π.injective.ne ne)
  rw [e]

theorem clique_mono (hp : Law p) (b : Graph α) {F G : (Fin n → α) → ℝ}
    (h : ∀ q, (∀ i, 0 < p (q i)) → F q ≤ G q) : clique b p F ≤ clique b p G := by
  apply Finset.sum_le_sum
  intro q _
  by_cases a : ∀ i, 0 < p (q i)
  · apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hp.1 _)
    exact mul_le_mul_of_nonneg_left (h _ a) (by unfold yes; split <;> norm_num)
  push Not at a
  obtain ⟨i,hi⟩ := a
  have eq := Finset.prod_eq_zero (s := Finset.univ) (f := fun j => p (q j))
    (Finset.mem_univ i) (le_antisymm hi (hp.1 _))
  simp [eq]

theorem clique_add (b : Graph α) (p : α → ℝ) (F G : (Fin n → α) → ℝ) :
    clique b p (fun q => F q + G q) = clique b p F + clique b p G := by
  simp only [clique,mul_add,draw_add]

theorem clique_sub (b : Graph α) (p : α → ℝ) (F G : (Fin n → α) → ℝ) :
    clique b p (fun q => F q - G q) = clique b p F - clique b p G := by
  simp only [clique,mul_sub,draw_sub]

theorem clique_mul (b : Graph α) (p : α → ℝ) (a : ℝ) (F : (Fin n → α) → ℝ) :
    clique b p (fun q => a * F q) = a * clique b p F := by
  simp only [clique,mul_left_comm a,← draw_mul]

theorem clique_sum {ι : Type} (b : Graph α) (p : α → ℝ) (s : Finset ι)
    (F : ι → (Fin n → α) → ℝ) :
    clique b p (fun q => ∑ j ∈ s, F j q) = ∑ j ∈ s, clique b p (F j) := by
  simp only [clique,draw,Finset.mul_sum]
  rw [Finset.sum_comm]

end RamseySeven.Mark
