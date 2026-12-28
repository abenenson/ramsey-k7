import RamseySeven.Comparison.Grid
import RamseySeven.Sampling.Sampling

/-! # Bernstein basis of degree eleven

The same linear subdivision works on scalar and vector coefficients.
Both children are scaled by 2048 to avoid division in the kernel.
-/

noncomputable section
namespace RamseySeven.Bernstein
open Grid
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option Elab.async false

structure Row (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
  c8 : R
  c9 : R
  c10 : R
  c11 : R

variable {R S : Type}

def map (f : R → S) (q : Row R) : Row S := ⟨
  f q.c0,
  f q.c1,
  f q.c2,
  f q.c3,
  f q.c4,
  f q.c5,
  f q.c6,
  f q.c7,
  f q.c8,
  f q.c9,
  f q.c10,
  f q.c11⟩

def rev (q : Row R) : Row R := ⟨
  q.c11, q.c10, q.c9, q.c8, q.c7, q.c6, q.c5, q.c4, q.c3, q.c2, q.c1, q.c0⟩

def lower [Add R] (scale : ℤ → R → R) (q : Row R) : Row R := ⟨
  scale 2048 q.c0,
  scale 1024 q.c0 + scale 1024 q.c1,
  scale 512 q.c0 + scale 1024 q.c1 + scale 512 q.c2,
  scale 256 q.c0 + scale 768 q.c1 + scale 768 q.c2 + scale 256 q.c3,
  scale 128 q.c0 + scale 512 q.c1 + scale 768 q.c2 + scale 512 q.c3 + scale 128 q.c4,
  scale 64 q.c0 + scale 320 q.c1 + scale 640 q.c2 + scale 640 q.c3 + scale 320 q.c4 + scale 64 q.c5,
  scale 32 q.c0 + scale 192 q.c1 + scale 480 q.c2 + scale 640 q.c3 + scale 480 q.c4 + scale 192 q.c5 + scale 32 q.c6,
  scale 16 q.c0 + scale 112 q.c1 + scale 336 q.c2 + scale 560 q.c3 + scale 560 q.c4 + scale 336 q.c5 + scale 112 q.c6 + scale 16 q.c7,
  scale 8 q.c0 + scale 64 q.c1 + scale 224 q.c2 + scale 448 q.c3 + scale 560 q.c4 + scale 448 q.c5 + scale 224 q.c6 + scale 64 q.c7 + scale 8 q.c8,
  scale 4 q.c0 + scale 36 q.c1 + scale 144 q.c2 + scale 336 q.c3 + scale 504 q.c4 + scale 504 q.c5 + scale 336 q.c6 + scale 144 q.c7 + scale 36 q.c8 + scale 4 q.c9,
  scale 2 q.c0 + scale 20 q.c1 + scale 90 q.c2 + scale 240 q.c3 + scale 420 q.c4 + scale 504 q.c5 + scale 420 q.c6 + scale 240 q.c7 + scale 90 q.c8 + scale 20 q.c9 + scale 2 q.c10,
  scale 1 q.c0 + scale 11 q.c1 + scale 55 q.c2 + scale 165 q.c3 + scale 330 q.c4 + scale 462 q.c5 + scale 462 q.c6 + scale 330 q.c7 + scale 165 q.c8 + scale 55 q.c9 + scale 11 q.c10 + scale 1 q.c11⟩

def higher [Add R] (scale : ℤ → R → R) (q : Row R) := rev (lower scale (rev q))

def each (p : R → S → Prop) (q : Row R) (r : Row S) :=
  p q.c0 r.c0 ∧
  p q.c1 r.c1 ∧
  p q.c2 r.c2 ∧
  p q.c3 r.c3 ∧
  p q.c4 r.c4 ∧
  p q.c5 r.c5 ∧
  p q.c6 r.c6 ∧
  p q.c7 r.c7 ∧
  p q.c8 r.c8 ∧
  p q.c9 r.c9 ∧
  p q.c10 r.c10 ∧
  p q.c11 r.c11

def test (p : R → S → Bool) (q : Row R) (r : Row S) :=
  p q.c0 r.c0 &&
  p q.c1 r.c1 &&
  p q.c2 r.c2 &&
  p q.c3 r.c3 &&
  p q.c4 r.c4 &&
  p q.c5 r.c5 &&
  p q.c6 r.c6 &&
  p q.c7 r.c7 &&
  p q.c8 r.c8 &&
  p q.c9 r.c9 &&
  p q.c10 r.c10 &&
  p q.c11 r.c11

theorem each_of_test {p : R → S → Bool} {q : Row R} {r : Row S}
    (h : test p q r = true) {g : R → S → Prop} (f : ∀ a b, p a b = true → g a b) :
    each g q r := by
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩ := h
  exact ⟨f _ _ h0, f _ _ h1, f _ _ h2, f _ _ h3, f _ _ h4, f _ _ h5, f _ _ h6, f _ _ h7, f _ _ h8, f _ _ h9, f _ _ h10, f _ _ h11⟩

def mix (q : Row ℝ) (x : ℝ) :=
  1 * x^0 * (1 - x)^11 * q.c0 +
  11 * x^1 * (1 - x)^10 * q.c1 +
  55 * x^2 * (1 - x)^9 * q.c2 +
  165 * x^3 * (1 - x)^8 * q.c3 +
  330 * x^4 * (1 - x)^7 * q.c4 +
  462 * x^5 * (1 - x)^6 * q.c5 +
  462 * x^6 * (1 - x)^5 * q.c6 +
  330 * x^7 * (1 - x)^4 * q.c7 +
  165 * x^8 * (1 - x)^3 * q.c8 +
  55 * x^9 * (1 - x)^2 * q.c9 +
  11 * x^10 * (1 - x)^1 * q.c10 +
  1 * x^11 * (1 - x)^0 * q.c11

def InUnit (x : ℝ) := 0 ≤ x ∧ x ≤ 1

theorem mix_mono {q r : Row ℝ} {x : ℝ} (hx : InUnit x) (h : each (· ≤ ·) q r) :
    mix q x ≤ mix r x := by
  obtain ⟨hx,hh⟩ := hx
  have hu := sub_nonneg.mpr hh
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := h
  unfold mix
  apply add_le_add
  apply add_le_add
  apply add_le_add
  apply add_le_add
  apply add_le_add
  apply add_le_add
  apply add_le_add
  apply add_le_add
  apply add_le_add
  apply add_le_add
  apply add_le_add
  all_goals exact mul_le_mul_of_nonneg_left (by assumption) (by positivity)

theorem mix_lower (q : Row ℝ) (x : ℝ) :
    mix (lower (fun n a => (n : ℝ) * a) q) x = 2048 * mix q (x/2) := by
  simp only [mix,lower,Int.cast_ofNat,Int.cast_one]
  ring

theorem mix_rev (q : Row ℝ) (x : ℝ) : mix (rev q) x = mix q (1-x) := by
  simp only [mix,rev,sub_sub_cancel]
  ring

theorem mix_higher (q : Row ℝ) (x : ℝ) :
    mix (higher (fun n a => (n : ℝ) * a) q) x = 2048 * mix q ((x+1)/2) := by
  rw [higher,mix_rev,mix_lower,mix_rev,show 1 - (1-x)/2 = (x+1)/2 by ring]

section
variable [Add R] (f : R → ℝ) (scale : ℤ → R → R)
  (ha : ∀ i j, f (i+j) = f i + f j) (hm : ∀ n i, f (scale n i) = (n : ℝ)*f i)
include ha hm

theorem push_lower (q : Row R) (x : ℝ) :
    mix (map f (lower scale q)) x = 2048 * mix (map f q) (x/2) := by
  rw [← mix_lower]
  simp only [map,lower,ha,hm]

theorem push_higher (q : Row R) (x : ℝ) :
    mix (map f (higher scale q)) x = 2048 * mix (map f q) ((x+1)/2) := by
  rw [← mix_higher]
  simp only [map,higher,rev,lower,ha,hm]

end

abbrev Line := Row ℤ
abbrev Patch := Row Line

def atLine (q : Line) (x : ℝ) := mix (map Int.cast q) x
def atPatch (q : Patch) (x y : ℝ) := mix (map (fun r => atLine r y) q) x

def plus (q r : Line) : Line := ⟨q.c0+r.c0,
  q.c1+r.c1,
  q.c2+r.c2,
  q.c3+r.c3,
  q.c4+r.c4,
  q.c5+r.c5,
  q.c6+r.c6,
  q.c7+r.c7,
  q.c8+r.c8,
  q.c9+r.c9,
  q.c10+r.c10,
  q.c11+r.c11⟩

instance : Add Line := ⟨plus⟩

def times (n : ℤ) (q : Line) : Line := map (n * ·) q

theorem atLine_add (x : ℝ) (q r : Line) :
    atLine (q+r) x = atLine q x + atLine r x := by
  change atLine (plus q r) x = _
  simp only [atLine,mix,map,plus,Int.cast_add]
  ring

theorem atLine_times (x : ℝ) (n : ℤ) (q : Line) :
    atLine (times n q) x = (n : ℝ) * atLine q x := by
  simp only [atLine,mix,map,times,Int.cast_mul]
  ring

theorem line_lower (q : Line) (x : ℝ) :
    atLine (lower (· * ·) q) x = 2048 * atLine q (x/2) :=
  push_lower Int.cast (· * ·) Int.cast_add Int.cast_mul q x

theorem line_higher (q : Line) (x : ℝ) :
    atLine (higher (· * ·) q) x = 2048 * atLine q ((x+1)/2) :=
  push_higher Int.cast (· * ·) Int.cast_add Int.cast_mul q x

theorem patch_lower (q : Patch) (x y : ℝ) :
    atPatch (lower times q) x y = 2048 * atPatch q (x/2) y :=
  push_lower (fun r => atLine r y) times (atLine_add y) (atLine_times y) q x

theorem patch_higher (q : Patch) (x y : ℝ) :
    atPatch (higher times q) x y = 2048 * atPatch q ((x+1)/2) y :=
  push_higher (fun r => atLine r y) times (atLine_add y) (atLine_times y) q x

end RamseySeven.Bernstein
