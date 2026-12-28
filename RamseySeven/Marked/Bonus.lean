import RamseySeven.Marked.Misses
import RamseySeven.Marked.Moments

/-! # Charging the two neighbourhoods

After exchanging the member with the outsider in the second sextic
term, the two six-clique probabilities have exactly the same sublaw.
-/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling
open scoped Classical

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}

def focus (p : α → ℝ) (b : Graph α) (f : α → α → ℝ) :=
  E p fun x => E p fun y => bit b x y * f x y

theorem focus_add (p : α → ℝ) (b : Graph α) (f g : α → α → ℝ) :
    focus p b (fun x y => f x y + g x y) = focus p b f + focus p b g := by
  simp only [focus,mul_add,E_add]

theorem focus_swap (p : α → ℝ) (hb : Symmetric b) (f : α → α → ℝ) :
    focus p b (fun x y => f y x) = focus p b f := by
  unfold focus
  rw [E_swap]
  congr 1
  funext x
  congr 1
  funext y
  rw [(bit_kernel hb).symm y x]

theorem focus_pair (p : α → ℝ) (b : Graph α) (f : Point → ℝ) :
    focus p b (fun x y => f (point p b x y)) +
    focus p (inv b) (fun x y => f (point p (inv b) x y)) = mean p b f := by
  simp only [focus,← E_add,mean]
  congr 1
  funext x
  congr 1
  funext y
  unfold pair actual
  rw [bit_opp]
  cases h : b x y <;> simp [opp,bit,h]

def certain (t : Ticket) (p : α → ℝ) (b : Graph α) (x y : α) :=
  K (bit b) (cross (bit b) p x y) 6 * weight t (point p b x y)

def alternate (t : Ticket) (p : α → ℝ) (b : Graph α) (x y : α) :=
  K (opp (bit b)) (cross (bit b) p x y) 6 * weight t (point p b x y)

private theorem select (t : Ticket) (hb : Symmetric b) (p : α → ℝ) (x y : α) (v : Fin 6 → α) :
    reward t (size (mask b (cons x v) y)) (oneBit (b x y)) (pair p b x y) =
      if misses b y v then
        bit b x y * weight t (point p b x y) +
        bit (inv b) x y * weight t (point p (inv b) y x)
      else 0 := by
  have size_eq : size (mask b (cons x v) y) = oneBit (b x y) + ∑ i, oneBit (b (v i) y) := by
    simp [size,mask,cons,Fin.sum_univ_succ]
  rw [size_eq,← none_iff hb,point_rev p (inv b) x y,bit_opp]
  cases h : b x y <;>
    simp [reward,oneBit,pair,actual,h,opp,bit,add_comm]

omit [Fintype α] in
theorem cross_eq (p : α → ℝ) (b : Graph α) (x y : α) :
    cross (bit b) p x y = cross (bit (inv b)) p y x := by
  rw [bit_opp,cross,cross,opp_opp,pins_comm]

theorem bonus_eq (t : Ticket) (hb : Symmetric b) (p : α → ℝ) :
    bonus t p b = focus p b (certain t p b) + focus p (inv b) (alternate t p (inv b)) := by
  rw [bonus,clique_succ hb,← focus_swap p (flip_sym hb)]
  simp only [focus,← E_add]
  congr 1
  funext x
  rw [clique_exchange]
  congr 1
  funext y
  change clique b (pin (bit b) p x) (fun v : Fin 6 → α =>
    reward t (size (mask b (cons x v) y)) (oneBit (b x y)) (pair p b x y)) = _
  simp only [select t hb]
  rw [restrict,clique_const hb]
  unfold certain alternate
  rw [← cross_eq p b x y,bit_opp,opp_opp]
  unfold cross
  ring

def sameFive (t : Ticket) (p : α → ℝ) (b : Graph α) (x y : α) :=
  K (bit b) (both (bit b) p x y) 5 * polynomial t (point p b x y)

def otherSeven (t : Ticket) (p : α → ℝ) (b : Graph α) (x y : α) :=
  K (opp (bit b)) (both (bit b) p x y) 7 * beta t (point p b x y)

theorem H_focus (t : Ticket) (hp : Law p) (hb : Symmetric b) :
    H t p b = focus p b (sameFive t p b) + focus p (inv b) (otherSeven t p (inv b)) := by
  rw [H_eq hp hb]
  unfold focus sameFive otherSeven
  rw [bit_opp,opp_opp]
  congr 1
  congr 1
  funext x
  congr 1
  funext y
  ring

def revenue (t : Ticket) (p : α → ℝ) (b : Graph α) (x y : α) :=
  mono (bit b) (cross (bit b) p x y) 6 * weight t (point p b x y) +
    (sameFive t p b x y + otherSeven t p b x y)

theorem split_costs (t : Ticket) (hp : Law p) (hb : Symmetric b) :
    costs t p b + costs t p (inv b) =
    focus p b (revenue t p b) + focus p (inv b) (revenue t p (inv b)) := by
  simp only [costs,H_focus t hp hb,H_focus t hp (flip_sym hb),bonus_eq t hb,
    bonus_eq t (flip_sym hb),inv_inv]
  have e (g : Graph α) : focus p g (revenue t p g) =
      focus p g (certain t p g) + focus p g (alternate t p g) +
      (focus p g (sameFive t p g) + focus p g (otherSeven t p g)) := by
    unfold revenue certain alternate mono
    simp only [add_mul,focus_add]
  rw [e,e]
  ring

end RamseySeven.Mark
