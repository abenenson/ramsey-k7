import RamseySeven.Comparison.Quartic.Tree
import RamseySeven.Comparison.Quartic.Forms

/-! # Soundness of a quartic certificate on one tetrahedron -/

noncomputable section
namespace RamseySeven.Poly
open Grid Mark

def tail : Expr := lit 1 - x₁ - x₂ - x₃

def simplex : Box := ⟨x₁,x₂,x₃,tail⟩

def agrees (t : Ticket) (j i : Nat) (u : ℤ) (v : Box) (q : Tetra.Net) :=
  Grid.check (compareForm t j i (lit u) v) (Tetra.expand q x₁ x₂ x₃ tail)

theorem transfer {t : Ticket} {j i : Nat} {u : ℤ} {v : Box} {q : Tetra.Net}
    (eq : agrees t j i u v q = true) (pos : Tetra.Good q)
    (hu : 0 < u) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hd : 0 ≤ 1-x-y-z) {w : Four} (hw : v.rep x y z u w) :
    0 ≤ deficit t j i w := by
  have h := Grid.sound (f := compareForm t j i (lit u) v) eq x y z
  rw [compare_eq t j i (eval_lit _ _ _ _) hw,Tetra.expand_val] at h
  simp only [tail,eval_x₁,eval_x₂,eval_x₃,eval_minus,eval_lit,Int.cast_one] at h
  exact nonneg_of_mul_nonneg_right ((pos x y z _ hx hy hz hd).trans h.ge) (by positivity)

def Whole (t : Ticket) (j i : Nat) := ∀ w, Plausible w → 0 ≤ deficit t j i w

theorem on_simplex {t : Ticket} {j i : Nat} {q : Tetra.Net}
    (eq : agrees t j i 1 simplex q = true) (pos : Tetra.Good q) :
    Whole t j i := by
  rintro w ⟨a,b,c,d,sum,_⟩
  unfold Four.tot at sum
  have e : 1 - w.a - w.b - w.c = w.d := by linarith
  apply transfer eq pos (by decide) a b c (by rwa [e])
  simp [Box.rep,simplex,tail,e]

theorem quartic_of_whole {t : Ticket} (ok : ∀ j i, feasible j i → Whole t j i) :
    Quartic t := fun j i h w p => sub_nonneg.mp (ok j i h w p)

end RamseySeven.Poly
