import RamseySeven.Marked.Experiment
import RamseySeven.Sampling.Degree

/-! # Four-position symmetry and the ordinary marginal of a member -/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling

variable {α : Type} [Fintype α] {b : Graph α} {p : α → ℝ}

omit [Fintype α] in
theorem flip_sym (hb : Symmetric b) : Symmetric (inv b) := fun i j => congrArg (!·) (hb i j)

theorem marginal (hp : Law p) (hb : Symmetric b) (st : Stationary (bit b) p)
    (f : α → ℝ) :
    clique b p (fun q : Member → α => f (q 0)) +
    clique (inv b) p (fun q : Member → α => f (q 0)) =
      mono (bit b) p 7 * E p f := by
  have m (a : Graph α) (ha : Symmetric a) :
      clique a p (fun q : Member → α => f (q 0)) =
      E p (fun x => K (bit a) (pin (bit a) p x) 6 * f x) := by
    rw [clique_succ ha]
    change E p (fun x => clique a (pin (bit a) p x) (fun _ : Fin 6 → α => f x)) = _
    simp only [clique_const ha]
  rw [m b hb,m _ (flip_sym hb),bit_opp,← E_add,← E_mul]
  apply E_eq hp
  intro x hx
  rw [← add_mul,← st x hx]
  rfl

def corr (t : Ticket) (i u v a d c : Bool) :=
  t.delta (three i u v + 8 * three a d c)

def Balanced (t : Ticket) := ∀ i u v a d c : Bool,
  corr t (!i) (!u) (!v) (!a) (!d) (!c) = corr t i u v a d c ∧
  corr t i u v a d c + corr t a d i c u v +
    corr t c u a v d i + corr t v d c i u a = 0

def correction (t : Ticket) (b : Graph α) (x y z w : α) : ℝ :=
  (corr t (b x y) (b x z) (b x w) (b y z) (b y w) (b z w) : ℝ)

def quad (p : α → ℝ) (f : α → α → α → α → ℝ) :=
  E p fun x => trial p (f x)

theorem quad_rotate (p : α → ℝ) (f : α → α → α → α → ℝ) :
    quad p (fun x y z w => f y z w x) = quad p f := by
  unfold quad trial
  rw [E_swap]
  congr 1
  funext y
  rw [E_swap]
  congr 1
  funext z
  rw [E_swap]

theorem quad_zero (p : α → ℝ) (f : α → α → α → α → ℝ)
    (h : ∀ x y z w, f x y z w + f y z w x + f z w x y + f w x y z = 0) :
    quad p f = 0 := by
  have h1 := quad_rotate p f
  have h2 := quad_rotate p (fun x y z w => f y z w x)
  have h3 := quad_rotate p (fun x y z w => f z w x y)
  have a : quad p (fun x y z w =>
      f x y z w + f y z w x + f z w x y + f w x y z) = 0 := by
    simp [quad,trial,h,E]
  simp only [quad,trial_add,E_add] at a
  unfold quad at h1 h2 h3 ⊢
  linarith

theorem correction_zero (hp : Law p) (hb : Symmetric b) (st : Stationary (bit b) p)
    (t : Ticket) (ht : Balanced t) :
    clique b p (fun q : Member → α => trial p (correction t b (q 0))) +
    clique (inv b) p (fun q : Member → α => trial p (correction t (inv b) (q 0))) = 0 := by
  have e : correction t (inv b) = correction t b := by
    funext x y z w
    exact congrArg Int.cast (ht (b x y) (b x z) (b x w) (b y z) (b y w) (b z w)).1
  have h : quad p (correction t b) = 0 := by
    apply quad_zero
    intro x y z w
    unfold correction
    rw [hb y x,hb z x,hb w x,hb z y,hb w y,hb w z]
    exact_mod_cast (ht (b x y) (b x z) (b x w) (b y z) (b y w) (b z w)).2
  rw [e,marginal hp hb st (fun x => trial p (correction t b x))]
  exact (congrArg (fun a => mono (bit b) p 7 * a) h).trans (mul_zero _)

def move (t : Ticket) (p : α → ℝ) (b : Graph α) (q : Member → α) :=
  trial p fun y z w => (transition t.b (size (mask b q y)) (oneBit (b (q 0) y))
    (oneBit (b (q 0) z) + 2 * oneBit (b y z))
    (oneBit (b (q 0) w) + 2 * oneBit (b y w)) : ℝ)

theorem single_eq (t : Ticket) (p : α → ℝ) (b : Graph α) (q : Member → α) :
    single p b t q 0 = move t p b q - trial p (correction t b (q 0)) := by
  rw [single,move,← trial_sub]
  simp only [incident,edges,three_first,three_second,three_third,Int.cast_sub]
  rfl

def H (t : Ticket) (p : α → ℝ) (b : Graph α) :=
  clique b p (fun q : Member → α => double p b t (q 0) (q 1)) +
    clique b p (oppositeCost p b t)

theorem marked (hp : Law p) (hb : Symmetric b) (st : Stationary (bit b) p)
    (t : Ticket) (ht : PairOK t) (hs : Balanced t)
    (ok : 0 ≤ observed p b (report t)) (ok' : 0 ≤ observed p (inv b) (report t)) :
    H t p b + H t p (inv b) + mono (bit b) p 7 * (t.b 236 : ℝ) ≤
      clique b p (move t p b) + clique (inv b) p (move t p (inv b)) := by
  have l := marked_bound p b hp hb t ht ok
  have r := marked_bound p (inv b) hp (flip_sym hb) t ht ok'
  simp only [single_eq,clique_sub,bit_opp] at l r
  unfold H mono
  rw [add_mul]
  linarith [correction_zero hp hb st t hs]

end RamseySeven.Mark
