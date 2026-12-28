import RamseySeven.Marked.Symmetry

/-! # The ordered pair in its actual colour

All edges of the finite model are Boolean. The mixed-mass identity
is conditional on the first label and does not require that the two
sampled labels be distinct.
-/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling

structure Point where
  d : ℝ
  e : ℝ
  a : ℝ

def Point.h (X : Point) := X.d - X.a
def Point.k (X : Point) := X.e - X.a
def Point.reverse (X : Point) : Point := ⟨X.e,X.d,X.a⟩
def Point.gap (X : Point) := X.k - X.d * (1-X.d)
def Point.n (X : Point) := X.d^2 - X.a

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}

def point (p : α → ℝ) (b : Graph α) (x y : α) : Point :=
  ⟨degree (bit b) p x,degree (bit b) p y,common (bit b) p x y⟩

def actual (b : Graph α) (x y : α) := if b x y then b else inv b

def pair (p : α → ℝ) (b : Graph α) (x y : α) := point p (actual b x y) x y

def mean (p : α → ℝ) (b : Graph α) (f : Point → ℝ) :=
  E p fun x => E p fun y => f (pair p b x y)

omit [Fintype α] in
theorem inv_inv (b : Graph α) : inv (inv b) = b := by
  funext i j
  simp [inv]

omit [Fintype α] in
theorem actual_flip (b : Graph α) (x y : α) : actual (inv b) x y = actual b x y := by
  unfold actual
  rw [inv_inv]
  cases h : b x y <;> simp [inv,h]

theorem pair_flip (p : α → ℝ) (b : Graph α) (x y : α) :
    pair p (inv b) x y = pair p b x y := by rw [pair,actual_flip]; rfl

theorem point_rev (p : α → ℝ) (b : Graph α) (x y : α) :
    point p b y x = (point p b x y).reverse := by
  unfold point Point.reverse common both
  rw [pins_comm]

theorem pair_rev (p : α → ℝ) (hb : Symmetric b) (x y : α) :
    pair p b y x = (pair p b x y).reverse := by
  unfold pair actual
  rw [hb y x,point_rev]

theorem point_h (p : α → ℝ) (b : Graph α) (x y : α) :
    (point p b x y).h = mixed (bit b) p x y := by
  exact sub_eq_of_eq_add' (decompose _ _ _ _).symm

theorem point_k (p : α → ℝ) (b : Graph α) (x y : α) :
    (point p b x y).k = mixed (bit b) p y x := by
  rw [← point_h,point_rev]
  rfl

theorem mean_rev (p : α → ℝ) (hb : Symmetric b) (f : Point → ℝ) :
    mean p b (fun X => f X.reverse) = mean p b f := by
  unfold mean
  rw [E_swap]
  congr 1
  funext x
  congr 1
  funext y
  rw [pair_rev p hb x y]
  rfl

theorem mean_add (p : α → ℝ) (b : Graph α) (f g : Point → ℝ) :
    mean p b (fun X => f X + g X) = mean p b f + mean p b g := by
  simp only [mean,E_add]

theorem mean_sub (p : α → ℝ) (b : Graph α) (f g : Point → ℝ) :
    mean p b (fun X => f X - g X) = mean p b f - mean p b g := by
  simp only [mean,E_sub]

theorem mean_mul (p : α → ℝ) (b : Graph α) (c : ℝ) (f : Point → ℝ) :
    mean p b (fun X => c * f X) = c * mean p b f := by
  simp only [mean,E_mul]

theorem mean_const (hp : Law p) (b : Graph α) (c : ℝ) :
    mean p b (fun _ => c) = c := by simp only [mean,E_const hp]

theorem bit_mean (p : α → ℝ) (b : Graph α) (x : α) :
    E p (fun y => (oneBit (b x y) : ℝ)) = degree (bit b) p x := by
  simp [E,degree,mass,pin,bit,oneBit]

theorem mixed_mean_at (hp : Law p) (hb : Symmetric b) (x : α) :
    E p (fun y => (pair p b x y).k) =
      degree (bit b) p x * (1-degree (bit b) p x) := by
  let W := bit b
  let f := fun y z => W x y * (W y z * (1-W x z))
  let g := fun y z => (1-W x y) * ((1-W y z) * W x z)
  have e (y : α) : (pair p b x y).k = E p (f y) + E p (g y) := by
    rw [pair,point_k,← E_add]
    unfold mixed mass E
    refine Finset.sum_congr rfl fun z _ => ?_
    cases h : b x y <;> cases l : b x z <;> cases k : b y z <;>
      simp [actual,h,cross,pin,opp,f,g,W,bit,inv,l,k]
  simp only [e,E_add]
  rw [E_swap p g,← E_add]
  have join (y : α) : E p (f y) + E p (fun z => g z y) =
      W x y * (1-degree W p x) := by
    rw [← E_add,← deg_flip hp W x]
    change _ = W x y * E p (fun z => 1 - W x z)
    rw [← E_mul]
    congr 1
    funext z
    unfold f g
    rw [show W z y = W y z from (bit_kernel hb).symm z y]
    ring
  simp only [join,E_right]
  rfl

theorem pair_product (hp : Law p) (b : Graph α) (x y : α) :
    (pair p b x y).d * (1-(pair p b x y).d) =
      degree (bit b) p x * (1-degree (bit b) p x) := by
  unfold pair point actual
  split
  · rfl
  simp only [bit_opp,deg_flip hp]
  ring

theorem gap_zero (hp : Law p) (hb : Symmetric b) (x : α) :
    E p (fun y => (pair p b x y).gap) = 0 := by
  simp only [Point.gap,E_sub,pair_product hp,E_const hp,mixed_mean_at hp hb,sub_self]

theorem mean_n (hp : Law p) (hb : Symmetric b) : mean p b Point.n = 0 := by
  have g : mean p b Point.gap = 0 := by simp only [mean,gap_zero hp hb,E_const hp]
  have eq (X : Point) : X.n = X.gap + X.d - X.reverse.d := by
    unfold Point.n Point.gap Point.reverse Point.k
    ring
  rw [show Point.n = _ from funext eq,mean_sub,mean_add,mean_rev p hb Point.d,g,zero_add,sub_self]

end RamseySeven.Mark
