import RamseySeven.Comparison.Quartic.Forms
import RamseySeven.Comparison.Twins
import RamseySeven.Comparison.Bernstein.Patch

/-! # Integer forms for the sign and complementary-degree tests

The first variable parameterizes the degree interval. The second gives
the common neighbourhood as a fraction of the first degree. All
denominators are cleared uniformly across the pieces of the price curve.
-/

noncomputable section
namespace RamseySeven.Poly
open Grid Mark Bernstein
set_option maxHeartbeats 2000000

def pay3 (t : Ticket) (d h : Expr) :=
  let b := fun k => lit (t.b k)
  let u := lit 64
  b 144*u^3 + b 145*d*u^2 + b 146*h*u^2 +
  b 147*d^2*u + b 148*h*d*u + b 149*h^2*u +
  b 151*d^3 + b 152*h*d^2 + b 153*h^2*d + b 154*h^3

def affine (t : Ticket) (d a : Expr) :=
  lit (t.b 175)*lit 64 + (lit (t.b 176)-lit (t.b 175))*a + lit (t.b 150)*d

def off (t : Ticket) (d a h : Expr) :=
  let u := lit 64
  lit (t.b 236)*u^4 - (quart t 190 u d h + quart t 205 u d h) -
    lit (t.b 235)*(d^2 - a*u)*u^2

def fullDegree := lit 17 + lit 30 * x₁
def halfDegree (side : Bool) :=
  if side then lit 47 - lit 15 * x₁ else lit 17 + lit 15 * x₁

def signG (t : Ticket) :=
  lit 5336100 * quart t 220 (lit 64) fullDegree (fullDegree-fullDegree*x₂)
def signP (t : Ticket) :=
  lit 5336100 * pay3 t fullDegree (fullDegree-fullDegree*x₂)
def signB (t : Ticket) :=
  lit 5336100 * affine t fullDegree (fullDegree*x₂)

def priced (t : Ticket) (n c : Nat) (side : Bool) (r : Rate) :=
  let d := halfDegree side
  let a := d*x₂
  let h := d-a
  let u := lit 64
  lit 5336100 * d *
    (lit 3312392411600 * lit n * h^6 * quart t 220 u d h +
     lit 1000000000 * u^2 * a^5 * (lit r.1 * pay3 t d h + lit r.2 * a^2 * affine t d a) +
     lit c * lit n * u^6 * off t d a h)

variable (t : Ticket) {x y : ℝ} {d a h : Expr} {X : Point}

theorem pay3_eq (hd : d.val x y 0 = 64 * X.d) (hh : h.val x y 0 = 64 * X.h) :
    (pay3 t d h).val x y 0 = 64^3 * polynomial t X := by
  simp [pay3,hd,hh,polynomial]
  ring

theorem affine_eq (hd : d.val x y 0 = 64 * X.d) (ha : a.val x y 0 = 64 * X.a) :
    (affine t d a).val x y 0 = 64 * beta t X := by
  simp [affine,hd,ha,beta]
  ring

theorem off_eq (hd : d.val x y 0 = 64 * X.d) (ha : a.val x y 0 = 64 * X.a)
    (hh : h.val x y 0 = 64 * X.h) :
    (off t d a h).val x y 0 = 64^4 * offset t X := by
  have hu : (lit 64).val x y 0 = 64 := by simp
  simp only [off,eval_minus,eval_plus,eval_times,eval_power,quart_eq t _ hu hd hh,
    hd,ha,eval_lit,Int.cast_ofNat,offset,moments,M₀,M₁,Point.n]
  ring

theorem mixed_coord (hd : d.val x y 0 = 64 * X.d) (hy : X.d * y = X.a) :
    (d*x₂).val x y 0 = 64 * X.a ∧ (d-d*x₂).val x y 0 = 64 * X.h := by
  simp [hd,Point.h,mul_assoc,hy,mul_sub]

theorem signs (g : positive (signG t)) (p : positive (signP t))
    (b : positive (signB t)) : Signs t := by
  rintro X ⟨⟨l,r⟩,a,h⟩
  let x := (64 * X.d - 17) / 30
  let y := X.a / X.d
  have d : 0 < X.d := by linarith
  have hx : InUnit x := by unfold x; constructor <;> linarith
  have hy : InUnit y := ⟨div_nonneg a d.le,(div_le_one d).mpr h⟩
  have hd : fullDegree.val x y 0 = 64 * X.d := by simp [fullDegree,x]; ring
  obtain ⟨ha,hh⟩ := mixed_coord hd (show X.d * y = X.a from mul_div_cancel₀ _ d.ne')
  have hu : (lit 64).val x y 0 = 64 := by simp
  have A := g x y hx hy
  have B := p x y hx hy
  have C := b x y hx hy
  rw [signG,eval_times,eval_lit,Int.cast_ofNat,quart_eq t _ hu hd hh] at A
  rw [signP,eval_times,eval_lit,Int.cast_ofNat,pay3_eq t hd hh] at B
  rw [signB,eval_times,eval_lit,Int.cast_ofNat,affine_eq t hd ha] at C
  unfold weight
  exact ⟨by linarith only [A],by linarith only [B],by linarith only [C]⟩

def scale (n : Nat) : ℝ := 5336100 * 64^11 * 10^9 * n

theorem priced_eq {n : Nat} (hn : 0 < n) (c : Nat) (side : Bool) (r : Rate)
    (hd : (halfDegree side).val x y 0 = 64 * X.d) (hy : X.d * y = X.a) :
    (priced t n c side r).val x y 0 = scale n * phi t n (c/10^9) r X := by
  obtain ⟨ha,hh⟩ := mixed_coord hd hy
  have hu : (lit 64).val x y 0 = 64 := by simp
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold priced
  simp only [eval_plus,eval_times,eval_power,eval_lit,Int.cast_ofNat,Int.cast_natCast,
    quart_eq t _ hu hd hh,pay3_eq t hd hh,affine_eq t hd ha,off_eq t hd ha hh]
  rw [hh,hd,eval_x₂,mul_assoc (64 : ℝ) X.d y,hy]
  unfold scale phi floorCost weight bill
  field_simp
  ring

theorem twins {n c : Nat} (hn : 0 < n) (lines : List Rate) (m : Mesh)
    (ok : ∀ r ∈ lines, ∀ side, lowerBound side m (priced t n c side r)) :
    Twins t n lines (c / 10^9) := by
  rintro X Y ⟨⟨l,_⟩,a,h⟩ ⟨⟨k,_⟩,b,j⟩ half e r hr s hs
  let x := (64*X.d-17)/15
  have dx : 0 < X.d := by linarith
  have dy : 0 < Y.d := by linarith
  have hx : InUnit x := by unfold x; constructor <;> linarith
  have u : InUnit (X.a / X.d) := ⟨div_nonneg a dx.le,(div_le_one dx).mpr h⟩
  have v : InUnit (Y.a / Y.d) := ⟨div_nonneg b dy.le,(div_le_one dy).mpr j⟩
  have p := ok r hr false _ _ hx u
  have q := ok s hs true _ _ hx v
  rw [priced_eq t hn c false r (X := X) (by simp [halfDegree,x]; ring)
    (mul_div_cancel₀ _ dx.ne')] at p
  rw [priced_eq t hn c true s (X := Y) (by simp [halfDegree,x,e]; ring)
    (mul_div_cancel₀ _ dy.ne')] at q
  have g := (gap m x).trans_le (add_le_add p q)
  rw [← mul_add] at g
  exact pos_of_mul_pos_right g (by unfold scale; positivity)

end RamseySeven.Poly
