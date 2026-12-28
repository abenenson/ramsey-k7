module
public import RamseySeven.OrderEight.Coverage.Cover
public import Mathlib.Algebra.Polynomial.Roots

/-! # Certifying polynomial identities on an integer grid

Track the three separate degree bounds by construction. The inputs
to the equality test can be unrelated expressions. The conclusion is
an identity for arbitrary real arguments.
-/

@[expose] public noncomputable section
namespace RamseySeven.Grid
open Polynomial Comparison.Cover

def Bound (f : ℝ → ℝ) (d : Nat) :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ x, f x = p.eval x

namespace Bound
variable {f g : ℝ → ℝ} {d e : Nat}

theorem constant (r : ℝ) : Bound (fun _ => r) 0 :=
  ⟨C r,by simp,by simp⟩

theorem ident : Bound (fun x => x) 1 := ⟨X,by simp,by simp⟩

theorem add (a : Bound f d) (b : Bound g e) : Bound (fun x => f x + g x) (max d e) := by
  obtain ⟨p,hp,hf⟩ := a
  obtain ⟨q,hq,hg⟩ := b
  exact ⟨p+q,natDegree_add_le_of_le hp hq,fun x => by simp only [hf,hg,eval_add]⟩

theorem sub (a : Bound f d) (b : Bound g e) : Bound (fun x => f x - g x) (max d e) := by
  obtain ⟨p,hp,hf⟩ := a
  obtain ⟨q,hq,hg⟩ := b
  exact ⟨p-q,natDegree_sub_le_of_le hp hq,fun x => by simp only [hf,hg,eval_sub]⟩

theorem mul (a : Bound f d) (b : Bound g e) : Bound (fun x => f x * g x) (d+e) := by
  obtain ⟨p,hp,hf⟩ := a
  obtain ⟨q,hq,hg⟩ := b
  exact ⟨p*q,natDegree_mul_le_of_le hp hq,fun x => by simp only [hf,hg,eval_mul]⟩

theorem pow (a : Bound f d) (n : Nat) : Bound (fun x => f x ^ n) (n*d) := by
  obtain ⟨p,hp,hf⟩ := a
  exact ⟨p^n,natDegree_pow_le_of_le n hp,fun x => by simp only [hf,eval_pow]⟩

theorem ext (a : Bound f d) (b : Bound g e)
    (h : ∀ i : Nat, i < max d e + 1 → f i = g i) (x : ℝ) : f x = g x := by
  obtain ⟨p,hp,hf⟩ := a.sub b
  dsimp only at hf
  let index := fun i : Fin (max d e + 1) => (i.val : ℝ)
  have inj : Function.Injective index := fun _ _ he => Fin.ext (Nat.cast_injective he)
  have z : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p inj
    · intro i
      rw [← hf]
      exact sub_eq_zero.mpr (h i i.isLt)
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le hp
  rw [← sub_eq_zero, hf,z,eval_zero]

end Bound

structure Expr where
  calcZ : ℤ → ℤ → ℤ → ℤ
  val : ℝ → ℝ → ℝ → ℝ
  dx : Nat
  dy : Nat
  dz : Nat
  realZ : ∀ a b c : ℤ, (calcZ a b c : ℝ) = val a b c
  bx : ∀ y z, Bound (fun x => val x y z) dx
  by' : ∀ x z, Bound (fun y => val x y z) dy
  bz : ∀ x y, Bound (fun z => val x y z) dz

def lit (n : ℤ) : Expr where
  calcZ _ _ _ := n
  val _ _ _ := n
  dx := 0
  dy := 0
  dz := 0
  realZ _ _ _ := rfl
  bx _ _ := Bound.constant _
  by' _ _ := Bound.constant _
  bz _ _ := Bound.constant _

def x₁ : Expr := ⟨fun x _ _ => x,fun x _ _ => x,1,0,0,fun _ _ _ => rfl,
  fun _ _ => Bound.ident,fun _ _ => Bound.constant _,fun _ _ => Bound.constant _⟩
def x₂ : Expr := ⟨fun _ y _ => y,fun _ y _ => y,0,1,0,fun _ _ _ => rfl,
  fun _ _ => Bound.constant _,fun _ _ => Bound.ident,fun _ _ => Bound.constant _⟩
def x₃ : Expr := ⟨fun _ _ z => z,fun _ _ z => z,0,0,1,fun _ _ _ => rfl,
  fun _ _ => Bound.constant _,fun _ _ => Bound.constant _,fun _ _ => Bound.ident⟩

instance : Add Expr where
  add f g := {
    calcZ := fun a b c => f.calcZ a b c + g.calcZ a b c
    val := fun x y z => f.val x y z + g.val x y z
    dx := max f.dx g.dx
    dy := max f.dy g.dy
    dz := max f.dz g.dz
    realZ := fun a b c => by rw [Int.cast_add,f.realZ,g.realZ]
    bx := fun y z => (f.bx y z).add (g.bx y z)
    by' := fun x z => (f.by' x z).add (g.by' x z)
    bz := fun x y => (f.bz x y).add (g.bz x y) }

instance : Sub Expr where
  sub f g := {
    calcZ := fun a b c => f.calcZ a b c - g.calcZ a b c
    val := fun x y z => f.val x y z - g.val x y z
    dx := max f.dx g.dx
    dy := max f.dy g.dy
    dz := max f.dz g.dz
    realZ := fun a b c => by rw [Int.cast_sub,f.realZ,g.realZ]
    bx := fun y z => (f.bx y z).sub (g.bx y z)
    by' := fun x z => (f.by' x z).sub (g.by' x z)
    bz := fun x y => (f.bz x y).sub (g.bz x y) }

instance : Mul Expr where
  mul f g := {
    calcZ := fun a b c => f.calcZ a b c * g.calcZ a b c
    val := fun x y z => f.val x y z * g.val x y z
    dx := f.dx + g.dx
    dy := f.dy + g.dy
    dz := f.dz + g.dz
    realZ := fun a b c => by rw [Int.cast_mul,f.realZ,g.realZ]
    bx := fun y z => (f.bx y z).mul (g.bx y z)
    by' := fun x z => (f.by' x z).mul (g.by' x z)
    bz := fun x y => (f.bz x y).mul (g.bz x y) }

instance : Pow Expr Nat where
  pow f n := {
    calcZ := fun a b c => f.calcZ a b c ^ n
    val := fun x y z => f.val x y z ^ n
    dx := n*f.dx
    dy := n*f.dy
    dz := n*f.dz
    realZ := fun a b c => by rw [Int.cast_pow,f.realZ]
    bx := fun y z => (f.bx y z).pow n
    by' := fun x z => (f.by' x z).pow n
    bz := fun x y => (f.bz x y).pow n }

@[simp] theorem eval_lit (n : ℤ) (x y z : ℝ) : (lit n).val x y z = n := rfl
@[simp] theorem eval_x₁ (x y z : ℝ) : x₁.val x y z = x := rfl
@[simp] theorem eval_x₂ (x y z : ℝ) : x₂.val x y z = y := rfl
@[simp] theorem eval_x₃ (x y z : ℝ) : x₃.val x y z = z := rfl
@[simp] theorem eval_plus (f g : Expr) (x y z : ℝ) :
    (f+g).val x y z = f.val x y z + g.val x y z := rfl
@[simp] theorem eval_minus (f g : Expr) (x y z : ℝ) :
    (f-g).val x y z = f.val x y z - g.val x y z := rfl
@[simp] theorem eval_times (f g : Expr) (x y z : ℝ) :
    (f*g).val x y z = f.val x y z * g.val x y z := rfl
@[simp] theorem eval_power (f : Expr) (n : Nat) (x y z : ℝ) :
    (f^n).val x y z = f.val x y z ^ n := rfl

def check (f g : Expr) :=
  every (fun i => every (fun j => every (fun k =>
    decide (f.calcZ i j k = g.calcZ i j k)) (max f.dz g.dz + 1))
      (max f.dy g.dy + 1)) (max f.dx g.dx + 1)

theorem sound {f g : Expr} (ok : check f g = true) (x y z : ℝ) :
    f.val x y z = g.val x y z := by
  refine Bound.ext (f.bx y z) (g.bx y z) (fun i hi => ?_) x
  refine Bound.ext (f.by' i z) (g.by' i z) (fun j hj => ?_) y
  refine Bound.ext (f.bz i j) (g.bz i j) (fun k hk => ?_) z
  have h : f.calcZ i j k = g.calcZ i j k :=
    of_decide_eq_true (every_spec (every_spec (every_spec ok hi) hj) hk)
  have he := congrArg (Int.cast (R := ℝ)) h
  simpa only [f.realZ,g.realZ,Int.cast_natCast] using he

end RamseySeven.Grid
