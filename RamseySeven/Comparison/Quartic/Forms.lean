import RamseySeven.Comparison.Grid
import RamseySeven.Marked.Moments

/-! # Integer homogeneous forms for the transition comparison -/

noncomputable section
namespace RamseySeven.Poly
open Grid Mark

def quart (t : Ticket) (o : Nat) (u d h : Expr) :=
  let f := fun k => lit (t.b (o+k))
  f 0*u^4 + f 1*d*u^3 + f 2*h*u^3 +
  f 3*d^2*u^2 + f 4*d*h*u^2 + f 5*h^2*u^2 +
  f 6*d^3*u + f 7*d^2*h*u + f 8*d*h^2*u + f 9*h^3*u +
  f 10*d^4 + f 11*d^3*h + f 12*d^2*h^2 + f 13*d*h^3 + f 14*h^4

structure Box where
  a : Expr
  b : Expr
  c : Expr
  d : Expr

def Box.eval (v : Box) (f : Nat → Expr) :=
  v.a * f 0 + v.b * f 1 + v.c * f 2 + v.d * f 3

def Box.rep (v : Box) (x y z s : ℝ) (w : Four) : Prop :=
  v.a.val x y z = s*w.a ∧ v.b.val x y z = s*w.b ∧
  v.c.val x y z = s*w.c ∧ v.d.val x y z = s*w.d

def trans (t : Ticket) (j i : Nat) (v : Box) :=
  v.eval fun a => v.eval fun b => lit (transition t.b j i a b)

def pointD (i : Nat) (v : Box) := if i = 1 then v.b+v.d else v.a+v.c
def pointE (i : Nat) (v : Box) := if i = 1 then v.c+v.d else v.a+v.b
def pointA (i : Nat) (v : Box) := if i = 1 then v.d else v.a

def null0 (t : Ticket) (u d e a : Expr) :=
  let b := fun i => lit (t.b i)
  lit 16*d*e*(d-e)*(b 239*u+b 240*a+b 241*(d+e)) +
    lit 4*b 242*(lit 2*d-u)^2*((e-a)*u-d*(u-d))

def null1 (t : Ticket) (i : Nat) (u d e a sx : Expr) :=
  let b := fun k => lit (t.b k)
  let p := lit 2 * sx - u
  (lit i * u - sx)*(lit 16*b 155*u^3 + lit 8*b 156*p*u^2 +
    lit 4*b 157*p^2*u + lit 2*b 158*p^3) +
    lit 8*b 159*p*((e-a)*u-d*(u-d))*u

def null2 (t : Ticket) (i j : Nat) (u sy : Expr) :=
  let p := lit 2 * sy - u
  (lit 7 * lit i - lit j)*p^3*
    (lit 2 * lit (t.b (158+2*j))*u + lit (t.b (159+2*j))*p)

def prize (t : Ticket) (j i : Nat) (u d e a : Expr) :=
  (if j = 1 ∧ i = 1 then quart t 220 u d (d-a) else lit 0) +
  (if j = 0 then quart t 220 u e (e-a) else lit 0)

def compareForm (t : Ticket) (j i : Nat) (u : Expr) (v : Box) :=
  let d := pointD i v
  let e := pointE i v
  let a := pointA i v
  lit 16 * (quart t 190 u d (d-a) + quart t 205 u e (e-a) -
    prize t j i u d e a - u^2 * trans t j i v) +
  null0 t u d e a + null1 t i u d e a (v.b+v.d) + null2 t i j u (v.c+v.d)

variable {x y z s : ℝ} {u d e a h sx sy : Expr} {v : Box} {w : Four} {X : Point}
  (t : Ticket) (j i : Nat)

theorem quart_eq (o : Nat) {D H : ℝ} (hu : u.val x y z = s)
    (hd : d.val x y z = s*D) (hh : h.val x y z = s*H) :
    (quart t o u d h).val x y z = s^4 * form t o D H := by
  simp [quart,hu,hd,hh,form]
  ring

theorem trans_eq (hv : v.rep x y z s w) :
    (trans t j i v).val x y z = s^2 * expectation t j i w := by
  obtain ⟨A,B,C,D⟩ := hv
  simp [trans,Box.eval,expectation,Four.eval,A,B,C,D]
  ring

theorem points (hv : v.rep x y z s w) :
    (pointD i v).val x y z = s*(w.ofHit i).d ∧
    (pointE i v).val x y z = s*(w.ofHit i).e ∧
    (pointA i v).val x y z = s*(w.ofHit i).a := by
  obtain ⟨A,B,C,D⟩ := hv
  by_cases r : i = 1 <;>
    simp [pointD,pointE,pointA,Four.ofHit,Four.x,Four.y,r,A,B,C,D,mul_add]

theorem zero_eq (hu : u.val x y z = s) (hd : d.val x y z = s*X.d)
    (he : e.val x y z = s*X.e) (ha : a.val x y z = s*X.a) :
    (null0 t u d e a).val x y z = 16*s^4 * N₀ t X := by
  simp [null0,hu,hd,he,ha,N₀,skew,Point.gap,Point.k]
  ring

theorem first_eq {S : ℝ} (hu : u.val x y z = s) (hd : d.val x y z = s*X.d)
    (he : e.val x y z = s*X.e) (ha : a.val x y z = s*X.a)
    (hs : sx.val x y z = s*S) :
    (null1 t i u d e a sx).val x y z = 16*s^4 * N₁ t i S X := by
  simp [null1,hu,hd,he,ha,hs,N₁,trend,Point.gap,Point.k]
  ring

theorem second_eq {S : ℝ} (hu : u.val x y z = s) (hs : sy.val x y z = s*S) :
    (null2 t i j u sy).val x y z = 16*s^4 * N₂ t i j S := by
  simp [null2,hu,hs,N₂]
  ring

theorem prize_eq (hu : u.val x y z = s) (hd : d.val x y z = s*X.d)
    (he : e.val x y z = s*X.e) (ha : a.val x y z = s*X.a) :
    (prize t j i u d e a).val x y z = s^4 * reward t j i X := by
  have dh : (d-a).val x y z = s*X.h := by simp [hd,ha,Point.h,mul_sub]
  have eh : (e-a).val x y z = s*X.k := by simp [he,ha,Point.k,mul_sub]
  unfold prize reward weight
  rw [eval_plus,mul_add]
  split_ifs <;> simp only [quart_eq t _ hu hd dh,quart_eq t _ hu he eh,
    eval_lit,Int.cast_zero,mul_zero,Point.reverse,Point.k,Point.h]

def deficit (t : Ticket) (j i : Nat) (w : Four) :=
  let X := w.ofHit i
  upper t X + N₁ t i w.x X + N₂ t i j w.y - (expectation t j i w + reward t j i X)

theorem compare_eq (hu : u.val x y z = s) (hv : v.rep x y z s w) :
    (compareForm t j i u v).val x y z = 16*s^4 * deficit t j i w := by
  obtain ⟨hd,he,ha⟩ := points i hv
  have dh : (pointD i v-pointA i v).val x y z = s*(w.ofHit i).h := by
    simp [hd,ha,Point.h,mul_sub]
  have eh : (pointE i v-pointA i v).val x y z = s*(w.ofHit i).k := by
    simp [he,ha,Point.k,mul_sub]
  have hs : (v.b+v.d).val x y z = s*w.x := by simp [hv.2.1,hv.2.2.2,Four.x,mul_add]
  have ht : (v.c+v.d).val x y z = s*w.y := by simp [hv.2.2.1,hv.2.2.2,Four.y,mul_add]
  simp only [compareForm,eval_plus,eval_minus,eval_times,eval_power,eval_lit,Int.cast_ofNat,
    quart_eq t _ hu hd dh,quart_eq t _ hu he eh,trans_eq t j i hv,prize_eq t j i hu hd he ha,
    zero_eq t hu hd he ha,first_eq t i hu hd he ha hs,second_eq t j i hu ht,hu,deficit,
    upper,M₀,M₁,Point.reverse,Point.k,Point.h]
  ring

end RamseySeven.Poly
