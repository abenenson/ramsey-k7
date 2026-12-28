import RamseySeven.Comparison.Bernstein.Curve

/-! # Linking integer grid tests to a bivariate Bernstein patch -/

noncomputable section
namespace RamseySeven.Bernstein
open Grid
set_option maxHeartbeats 2000000

def basis (q : Row Expr) (x : Expr) :=
  lit 1 * x^0 * (lit 1 - x)^11 * q.c0 +
  lit 11 * x^1 * (lit 1 - x)^10 * q.c1 +
  lit 55 * x^2 * (lit 1 - x)^9 * q.c2 +
  lit 165 * x^3 * (lit 1 - x)^8 * q.c3 +
  lit 330 * x^4 * (lit 1 - x)^7 * q.c4 +
  lit 462 * x^5 * (lit 1 - x)^6 * q.c5 +
  lit 462 * x^6 * (lit 1 - x)^5 * q.c6 +
  lit 330 * x^7 * (lit 1 - x)^4 * q.c7 +
  lit 165 * x^8 * (lit 1 - x)^3 * q.c8 +
  lit 55 * x^9 * (lit 1 - x)^2 * q.c9 +
  lit 11 * x^10 * (lit 1 - x)^1 * q.c10 +
  lit 1 * x^11 * (lit 1 - x)^0 * q.c11

theorem basis_value (q : Row Expr) (v : Expr) (x y z : ℝ) :
    (basis q v).val x y z =
      mix (map (fun a => a.val x y z) q) (v.val x y z) := by
  simp [basis,mix,map]

def encoded (a : Patch) := basis (map (fun r => basis (map lit r) x₂) a) x₁

theorem decode (a : Patch) (x y z : ℝ) : (encoded a).val x y z = atPatch a x y := by
  rw [encoded,basis_value,eval_x₁]
  unfold atPatch
  congr 1

def valid (f : Expr) (a : Patch) := Grid.check f (encoded a)

theorem identity {f : Expr} {a : Patch} (h : valid f a = true) (x y : ℝ) :
    f.val x y 0 = atPatch a x y :=
  (Grid.sound (f := f) (g := encoded a) h x y 0).trans (decode a x y 0)

def lowerBound (side : Bool) (m : Mesh) (f : Expr) : Prop :=
  ∀ x y, InUnit x → InUnit y → limit side m x ≤ f.val x y 0

theorem bound {f : Expr} {a : Patch} (eq : valid f a = true)
    {side : Bool} {m : Mesh} (ok : fits side m a = true) : lowerBound side m f := by
  intro x y hx hy
  rw [identity eq]
  exact fits_sound ok hx hy

def positive (f : Expr) : Prop := ∀ x y, InUnit x → InUnit y → 0 ≤ f.val x y 0

theorem nonnegative {f : Expr} {a : Patch} (eq : valid f a = true)
    {m : Mesh} (z : zeros m = true) (ok : fits false m a = true) : positive f := by
  intro x y hx hy
  exact (zeros_sound z hx).trans (bound eq ok x y hx hy)

end RamseySeven.Bernstein
