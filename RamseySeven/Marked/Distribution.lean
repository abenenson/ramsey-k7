import RamseySeven.Marked.Nulls

/-! # The four outcomes of one fresh trial at a marked pair -/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling

structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Four.x (v : Four) := v.b + v.d
def Four.y (v : Four) := v.c + v.d
def Four.tot (v : Four) := v.a + v.b + v.c + v.d

def Four.ofHit (v : Four) (i : Nat) : Point :=
  if i = 1 then ⟨v.x,v.y,v.d⟩ else ⟨v.a+v.c,v.a+v.b,v.a⟩

def Four.eval (v : Four) (f : Nat → ℝ) := v.a*f 0 + v.b*f 1 + v.c*f 2 + v.d*f 3

def expectation (t : Ticket) (j i : Nat) (v : Four) :=
  v.eval fun r => v.eval fun s => (transition t.b j i r s : ℝ)

def Inside (x : ℝ) : Prop := 17/64 ≤ x ∧ x ≤ 47/64

def Plausible (v : Four) : Prop := 0 ≤ v.a ∧ 0 ≤ v.b ∧ 0 ≤ v.c ∧ 0 ≤ v.d ∧
  v.tot = 1 ∧ Inside v.x ∧ Inside v.y

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}

def Regular (p : α → ℝ) (b : Graph α) :=
  ∀ x, 0 < p x → Inside (degree (bit b) p x)

theorem regular_flip (hp : Law p) (reg : Regular p b) : Regular p (inv b) := by
  intro x hx
  rw [bit_opp,deg_flip hp]
  obtain ⟨l,r⟩ := reg x hx
  constructor <;> linarith

def cell (p : α → ℝ) (b : Graph α) (x y : α) (i j : Bool) :=
  E p fun z => if b x z = i ∧ b y z = j then (1 : ℝ) else 0

def law4 (p : α → ℝ) (b : Graph α) (x y : α) : Four :=
  ⟨cell p b x y false false,cell p b x y true false,
    cell p b x y false true,cell p b x y true true⟩

def outcome (b : Graph α) (x y z : α) := oneBit (b x z) + 2 * oneBit (b y z)

theorem distribution (p : α → ℝ) (b : Graph α) (x y : α) (f : Nat → ℝ) :
    E p (fun z => f (outcome b x y z)) = (law4 p b x y).eval f := by
  simp only [Four.eval,law4,cell,← E_right,← E_add]
  congr 1
  funext z
  cases h : b x z <;> cases k : b y z <;> simp [h,k,outcome,oneBit]

theorem law_x (p : α → ℝ) (b : Graph α) (x y : α) :
    (law4 p b x y).x = degree (bit b) p x := by
  rw [← bit_mean]
  simp only [Four.x,law4,cell,← E_add]
  congr 1
  funext z
  cases b x z <;> cases b y z <;> simp [oneBit]

theorem law_y (p : α → ℝ) (b : Graph α) (x y : α) :
    (law4 p b x y).y = degree (bit b) p y := by
  rw [← bit_mean]
  simp only [Four.y,law4,cell,← E_add]
  congr 1
  funext z
  cases b x z <;> cases b y z <;> simp [oneBit]

theorem law_tot (hp : Law p) (b : Graph α) (x y : α) : (law4 p b x y).tot = 1 := by
  simpa [Four.eval,Four.tot,E_const hp] using
    (distribution p b x y (fun _ => 1)).symm

theorem plausible (hp : Law p) (reg : Regular p b) {x y : α} (hx : 0 < p x) (hy : 0 < p y) :
    Plausible (law4 p b x y) := by
  have ok (i j) : 0 ≤ cell p b x y i j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (hp.1 _) (by dsimp only; split <;> norm_num)
  rw [Plausible,law_x,law_y]
  exact ⟨ok _ _,ok _ _,ok _ _,ok _ _,law_tot hp _ _ _,reg _ hx,reg _ hy⟩

theorem true_cell (p : α → ℝ) (b : Graph α) (x y : α) :
    (law4 p b x y).d = common (bit b) p x y := by
  apply Finset.sum_congr rfl
  intro z _
  change p z * (if b x z = true ∧ b y z = true then 1 else 0) = both (bit b) p x y z
  cases h : b x z <;> cases k : b y z <;> simp [h,k,both,pin,bit]

theorem law_flip (p : α → ℝ) (b : Graph α) (x y : α) :
    law4 p (inv b) x y =
      ⟨(law4 p b x y).d,(law4 p b x y).c,(law4 p b x y).b,(law4 p b x y).a⟩ := by
  simp [law4,cell,inv]

theorem law_point (p : α → ℝ) (b : Graph α) (x y : α) :
    (law4 p b x y).ofHit (oneBit (b x y)) = pair p b x y := by
  have e (g : Graph α) : point p g x y =
      ⟨(law4 p g x y).x,(law4 p g x y).y,(law4 p g x y).d⟩ := by
    rw [law_x,law_y,true_cell]; rfl
  cases h : b x y
  · rw [pair,actual,ite_eq_right (by simp [h]),e,law_flip]
    simp [Four.ofHit,Four.x,Four.y,oneBit,add_comm]
  · rw [pair,actual,ite_eq_left h,e]
    rfl

theorem expectation_eq (p : α → ℝ) (b : Graph α) (t : Ticket) (j i : Nat) (x y : α) :
    E p (fun z => E p fun w => (transition t.b j i (outcome b x y z)
        (outcome b x y w) : ℝ)) = expectation t j i (law4 p b x y) := by
  let f := fun r s => (transition t.b j i r s : ℝ)
  have a (z) := distribution p b x y (f (outcome b x y z))
  change E p (fun z => E p fun w => f (outcome b x y z) (outcome b x y w)) = _
  simp_rw [a]
  exact distribution p b x y (fun r => (law4 p b x y).eval (f r))

theorem move_eq (p : α → ℝ) (b : Graph α) (t : Ticket) (q : Member → α) :
    move t p b q = E p fun y => expectation t (size (mask b q y))
      (oneBit (b (q 0) y)) (law4 p b (q 0) y) := by
  unfold move trial
  congr 1
  funext y
  exact expectation_eq p b t _ _ _ _

end RamseySeven.Mark
