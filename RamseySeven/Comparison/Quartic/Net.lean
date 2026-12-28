import RamseySeven.Comparison.Grid
import RamseySeven.Sampling.Sampling

/-! # Exact power coefficients on four rays

Replacing ray i by the sum of i and j and doubling the other rays
is a scaled midpoint subdivision. Both sides include the common face.
The 35 entries are coefficients of ordinary monomials of degree four.
-/

noncomputable section
namespace RamseySeven.Tetra
open Grid
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option Elab.async false

structure Net where
  c0004 : ℤ
  c0013 : ℤ
  c0022 : ℤ
  c0031 : ℤ
  c0040 : ℤ
  c0103 : ℤ
  c0112 : ℤ
  c0121 : ℤ
  c0130 : ℤ
  c0202 : ℤ
  c0211 : ℤ
  c0220 : ℤ
  c0301 : ℤ
  c0310 : ℤ
  c0400 : ℤ
  c1003 : ℤ
  c1012 : ℤ
  c1021 : ℤ
  c1030 : ℤ
  c1102 : ℤ
  c1111 : ℤ
  c1120 : ℤ
  c1201 : ℤ
  c1210 : ℤ
  c1300 : ℤ
  c2002 : ℤ
  c2011 : ℤ
  c2020 : ℤ
  c2101 : ℤ
  c2110 : ℤ
  c2200 : ℤ
  c3001 : ℤ
  c3010 : ℤ
  c3100 : ℤ
  c4000 : ℤ

def val (q : Net) (a b c d : ℝ) : ℝ :=
  (q.c0004 : ℝ) * d^4 +
  (q.c0013 : ℝ) * c * d^3 +
  (q.c0022 : ℝ) * c^2 * d^2 +
  (q.c0031 : ℝ) * c^3 * d +
  (q.c0040 : ℝ) * c^4 +
  (q.c0103 : ℝ) * b * d^3 +
  (q.c0112 : ℝ) * b * c * d^2 +
  (q.c0121 : ℝ) * b * c^2 * d +
  (q.c0130 : ℝ) * b * c^3 +
  (q.c0202 : ℝ) * b^2 * d^2 +
  (q.c0211 : ℝ) * b^2 * c * d +
  (q.c0220 : ℝ) * b^2 * c^2 +
  (q.c0301 : ℝ) * b^3 * d +
  (q.c0310 : ℝ) * b^3 * c +
  (q.c0400 : ℝ) * b^4 +
  (q.c1003 : ℝ) * a * d^3 +
  (q.c1012 : ℝ) * a * c * d^2 +
  (q.c1021 : ℝ) * a * c^2 * d +
  (q.c1030 : ℝ) * a * c^3 +
  (q.c1102 : ℝ) * a * b * d^2 +
  (q.c1111 : ℝ) * a * b * c * d +
  (q.c1120 : ℝ) * a * b * c^2 +
  (q.c1201 : ℝ) * a * b^2 * d +
  (q.c1210 : ℝ) * a * b^2 * c +
  (q.c1300 : ℝ) * a * b^3 +
  (q.c2002 : ℝ) * a^2 * d^2 +
  (q.c2011 : ℝ) * a^2 * c * d +
  (q.c2020 : ℝ) * a^2 * c^2 +
  (q.c2101 : ℝ) * a^2 * b * d +
  (q.c2110 : ℝ) * a^2 * b * c +
  (q.c2200 : ℝ) * a^2 * b^2 +
  (q.c3001 : ℝ) * a^3 * d +
  (q.c3010 : ℝ) * a^3 * c +
  (q.c3100 : ℝ) * a^3 * b +
  (q.c4000 : ℝ) * a^4

def expand (q : Net) (a b c d : Expr) : Expr :=
  lit q.c0004 * d^4 +
  lit q.c0013 * c * d^3 +
  lit q.c0022 * c^2 * d^2 +
  lit q.c0031 * c^3 * d +
  lit q.c0040 * c^4 +
  lit q.c0103 * b * d^3 +
  lit q.c0112 * b * c * d^2 +
  lit q.c0121 * b * c^2 * d +
  lit q.c0130 * b * c^3 +
  lit q.c0202 * b^2 * d^2 +
  lit q.c0211 * b^2 * c * d +
  lit q.c0220 * b^2 * c^2 +
  lit q.c0301 * b^3 * d +
  lit q.c0310 * b^3 * c +
  lit q.c0400 * b^4 +
  lit q.c1003 * a * d^3 +
  lit q.c1012 * a * c * d^2 +
  lit q.c1021 * a * c^2 * d +
  lit q.c1030 * a * c^3 +
  lit q.c1102 * a * b * d^2 +
  lit q.c1111 * a * b * c * d +
  lit q.c1120 * a * b * c^2 +
  lit q.c1201 * a * b^2 * d +
  lit q.c1210 * a * b^2 * c +
  lit q.c1300 * a * b^3 +
  lit q.c2002 * a^2 * d^2 +
  lit q.c2011 * a^2 * c * d +
  lit q.c2020 * a^2 * c^2 +
  lit q.c2101 * a^2 * b * d +
  lit q.c2110 * a^2 * b * c +
  lit q.c2200 * a^2 * b^2 +
  lit q.c3001 * a^3 * d +
  lit q.c3010 * a^3 * c +
  lit q.c3100 * a^3 * b +
  lit q.c4000 * a^4

theorem expand_val (q : Net) (a b c d : Expr) (x y z : ℝ) :
    (expand q a b c d).val x y z =
    val q (a.val x y z) (b.val x y z) (c.val x y z) (d.val x y z) := by
  simp [expand,val]

def leaf (q : Net) :=
  decide (0 ≤ q.c0004) &&
  decide (0 ≤ q.c0013) &&
  decide (0 ≤ q.c0022) &&
  decide (0 ≤ q.c0031) &&
  decide (0 ≤ q.c0040) &&
  decide (0 ≤ q.c0103) &&
  decide (0 ≤ q.c0112) &&
  decide (0 ≤ q.c0121) &&
  decide (0 ≤ q.c0130) &&
  decide (0 ≤ q.c0202) &&
  decide (0 ≤ q.c0211) &&
  decide (0 ≤ q.c0220) &&
  decide (0 ≤ q.c0301) &&
  decide (0 ≤ q.c0310) &&
  decide (0 ≤ q.c0400) &&
  decide (0 ≤ q.c1003) &&
  decide (0 ≤ q.c1012) &&
  decide (0 ≤ q.c1021) &&
  decide (0 ≤ q.c1030) &&
  decide (0 ≤ q.c1102) &&
  decide (0 ≤ q.c1111) &&
  decide (0 ≤ q.c1120) &&
  decide (0 ≤ q.c1201) &&
  decide (0 ≤ q.c1210) &&
  decide (0 ≤ q.c1300) &&
  decide (0 ≤ q.c2002) &&
  decide (0 ≤ q.c2011) &&
  decide (0 ≤ q.c2020) &&
  decide (0 ≤ q.c2101) &&
  decide (0 ≤ q.c2110) &&
  decide (0 ≤ q.c2200) &&
  decide (0 ≤ q.c3001) &&
  decide (0 ≤ q.c3010) &&
  decide (0 ≤ q.c3100) &&
  decide (0 ≤ q.c4000)

def Good (q : Net) := ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ val q a b c d

theorem leaf_good (q : Net) (h : leaf q = true) : Good q := by
  intro a b c d ha hb hc hd
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩,h24⟩,h25⟩,h26⟩,h27⟩,h28⟩,h29⟩,h30⟩,h31⟩,h32⟩,h33⟩,h34⟩ := h
  unfold val
  positivity

end RamseySeven.Tetra
