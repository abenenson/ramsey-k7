import RamseySeven.Marked.Distribution

/-! # The transition comparison reduces the experiment to two moments -/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Sampling Catalogue

def form (t : Ticket) (o : Nat) (d h : ℝ) :=
  (t.b o : ℝ) + t.b (o+1)*d + t.b (o+2)*h +
  t.b (o+3)*d^2 + t.b (o+4)*d*h + t.b (o+5)*h^2 +
  t.b (o+6)*d^3 + t.b (o+7)*d^2*h + t.b (o+8)*d*h^2 + t.b (o+9)*h^3 +
  t.b (o+10)*d^4 + t.b (o+11)*d^3*h + t.b (o+12)*d^2*h^2 +
  t.b (o+13)*d*h^3 + t.b (o+14)*h^4

def M₀ (t : Ticket) (X : Point) := form t 190 X.d X.h
def M₁ (t : Ticket) (X : Point) := form t 205 X.d X.h
def weight (t : Ticket) (X : Point) := form t 220 X.d X.h
def moments (t : Ticket) (X : Point) := M₀ t X + M₁ t X

def reward (t : Ticket) (j i : Nat) (X : Point) :=
  (if j = 1 ∧ i = 1 then weight t X else 0) +
  (if j = 0 then weight t X.reverse else 0)

def upper (t : Ticket) (X : Point) := M₀ t X + M₁ t X.reverse + N₀ t X

def feasible (j i : Nat) := i ≤ 1 ∧ i ≤ j ∧ j ≤ i+6

def Quartic (t : Ticket) : Prop :=
  ∀ j i, feasible j i → ∀ v : Four, Plausible v →
    expectation t j i v + reward t j i (v.ofHit i) ≤
      upper t (v.ofHit i) + N₁ t i v.x (v.ofHit i) + N₂ t i j v.y

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}

def bonus (t : Ticket) (p : α → ℝ) (b : Graph α) :=
  clique b p fun q : Member → α => E p fun y =>
    reward t (size (mask b q y)) (oneBit (b (q 0) y)) (pair p b (q 0) y)

omit [Fintype α] in
theorem possible (b : Graph α) (q : Member → α) (y : α) :
    feasible (size (mask b q y)) (oneBit (b (q 0) y)) := by
  have bit1 (x : Bool) : oneBit x ≤ 1 := by cases x <;> decide
  have h : ∑ i : Fin 6, mask b q y i.succ ≤ 6 := by
    simpa [mask] using Finset.sum_le_sum (s := Finset.univ)
      (fun i : Fin 6 => fun _ => bit1 (b (q i.succ) y))
  rw [feasible,size,Fin.sum_univ_succ]
  exact ⟨bit1 _,Nat.le_add_right _ _,Nat.add_le_add_left h _⟩

theorem one_side (hp : Law p) (hb : Symmetric b) (reg : Regular p b)
    {t : Ticket} (ok : Quartic t) :
    clique b p (move t p b) + bonus t p b ≤
      clique b p (fun q : Member → α => E p fun y => upper t (pair p b (q 0) y)) := by
  rw [← add_zero (clique b p (fun q : Member → α => E p fun y => upper t (pair p b (q 0) y))),
    ← null_two p b t,← clique_add,bonus,← clique_add]
  apply clique_mono hp
  intro q hq
  rw [move_eq,← E_add,← E_add]
  have h := null_one hp hb t (q 0)
  let f := fun y => upper t (pair p b (q 0) y)
  let g := fun y => N₁ t (oneBit (b (q 0) y)) (degree (bit b) p (q 0)) (pair p b (q 0) y)
  let k := fun y => N₂ t (oneBit (b (q 0) y)) (size (mask b q y)) (degree (bit b) p y)
  have eq : E p (fun y => f y + g y + k y) = E p (fun y => f y + k y) := by
    rw [E_add,E_add,E_add,show E p g = 0 from h,add_zero]
  rw [← eq]
  apply E_mono hp
  intro y hy
  have r := ok _ _ (possible b q y) _ (plausible hp reg (hq 0) hy)
  rw [law_point,law_x,law_y] at r
  exact r

def Marked (t : Ticket) : Prop :=
  ∀ {α : Type} [Fintype α] {b : Graph α} {p : α → ℝ},
    Law p → Symmetric b → Stationary (bit b) p →
    H t p b + H t p (inv b) + mono (bit b) p 7 * (t.b 236 : ℝ) ≤
      clique b p (move t p b) + clique (inv b) p (move t p (inv b))

def costs (t : Ticket) (p : α → ℝ) (b : Graph α) := bonus t p b + H t p b

theorem moment_bound (hp : Law p) (hb : Symmetric b) (reg : Regular p b)
    (st : Stationary (bit b) p) {t : Ticket} (ok : Quartic t) (mk : Marked t) :
    costs t p b + costs t p (inv b) + mono (bit b) p 7 * (t.b 236 : ℝ) ≤
      mono (bit b) p 7 * mean p b (moments t) := by
  have h := add_le_add (one_side hp hb reg ok)
    (one_side hp (flip_sym hb) (regular_flip hp reg) ok)
  simp only [pair_flip] at h
  rw [marginal hp hb st (fun x => E p fun y => upper t (pair p b x y))] at h
  have e : mean p b (upper t) = mean p b (moments t) := by
    unfold upper moments
    rw [mean_add,mean_add,mean_rev p hb (M₁ t),null_zero hp hb,add_zero,mean_add]
  rw [← e]
  unfold costs mean
  linarith only [h,mk hp hb st]

end RamseySeven.Mark
