import RamseySeven.Sampling.Minority
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import RamseySeven.Comparison.Twins
import RamseySeven.FivePrice.Prices
import RamseySeven.FivePrice.Ticket

/-! # Positivity cutoffs for the finite estimates

We locate the first positive bound on each parity by comparing the minority-loop
loss with the five-price constant. We also locate the cutoff for the coarser
collision estimate. Failure of an estimate to give a positive bound says
nothing about whether a colouring with zero monochromatic fraction exists.
-/

namespace RamseySeven.Remarks.ParityCutoffs

/-- On even orders the loop loss is exactly `21 / (64 * k)` at order `2 * k`. -/
theorem loopLoss_even_iff {n : ℕ} (hn : 0 < n) (he : Even n) :
    loopLoss n < (2503450279 : ℝ) / 10 ^ 17 ↔ 26213824 ≤ n := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp he
  have hk : 0 < k := by omega
  have h : loopLoss (2 * k) = 21 / (64 * (k : ℝ)) := by
    unfold loopLoss
    rw [show (2 * k + 1) / 2 = k by omega]
    push_cast
    field_simp
    norm_num
  rw [h, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  omega

private theorem odd_loss {n : ℕ} (hn : 0 < n) (ho : Odd n) :
    loopLoss n = 21 / (32 * ((n : ℝ) * ((n : ℝ) / (n + 1)) ^ 5)) := by
  have h : (((n + 1) / 2 : ℕ) : ℝ) = ((n : ℝ) + 1) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Nat.odd_iff] at ho
    exact_mod_cast (show (n + 1) / 2 * 2 = n + 1 by omega)
  unfold loopLoss
  rw [h]
  field_simp
  norm_num

private theorem odd_denominator_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    32 * (x * (x / (x + 1)) ^ 5) ≤ 32 * (y * (y / (y + 1)) ^ 5) := by
  have hy := hx.trans_le hxy
  have h : x / (x + 1) ≤ y / (y + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hxy]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hxy (pow_le_pow_left₀ (by positivity) h 5) (by positivity) hy.le)
    (by positivity)

/-- The first odd order where the minority-loop loss is below the constant. -/
theorem loopLoss_odd_iff {n : ℕ} (hn : 0 < n) (ho : Odd n) :
    loopLoss n < (2503450279 : ℝ) / 10 ^ 17 ↔ 26213829 ≤ n := by
  rw [odd_loss hn ho, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra hsmall
    rw [Nat.odd_iff] at ho
    have hle : (n : ℝ) ≤ 26213827 := by exact_mod_cast (show n ≤ 26213827 by omega)
    have hb := h.trans_le (mul_le_mul_of_nonneg_left
      (odd_denominator_mono (by positivity) hle) (by positivity))
    norm_num at hb
  · intro h
    have hle : (26213829 : ℝ) ≤ n := by exact_mod_cast h
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
      (odd_denominator_mono (by positivity) hle) (by positivity))
    norm_num

/-- Exact cutoff for the coarser collision estimate on all positive orders. -/
theorem coarse_iff {n : ℕ} (hn : 0 < n) :
    (21 : ℝ) / n < (2503450279 : ℝ) / 10 ^ 17 ↔ 838842305 ≤ n := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  omega

/-- The refined estimate is positive from this order onward on both parities. -/
theorem loopLoss_eventually {n : ℕ} (hn : 26213828 ≤ n) :
    loopLoss n < (2503450279 : ℝ) / 10 ^ 17 := by
  rcases Nat.even_or_odd n with he | ho
  · exact (loopLoss_even_iff (by omega) he).2 (by omega)
  · apply (loopLoss_odd_iff (by omega) ho).2
    rw [Nat.odd_iff] at ho
    omega

/-- The order immediately below the uniform cutoff still fails the strict test. -/
theorem loopLoss_last_failure :
    ¬ loopLoss 26213827 < (2503450279 : ℝ) / 10 ^ 17 := by
  rw [loopLoss_odd_iff (n := 26213827) (by norm_num) (by rw [Nat.odd_iff])]
  norm_num

#print axioms loopLoss_even_iff
#print axioms odd_loss
#print axioms odd_denominator_mono
#print axioms loopLoss_odd_iff
#print axioms coarse_iff
#print axioms loopLoss_eventually
#print axioms loopLoss_last_failure

end RamseySeven.Remarks.ParityCutoffs

/-!
# An unequal-degree test for the five fixed prices

At the sample in Appendix E, the smallest of the listed bills on each side
gives an affine sum with negative slope. Its zero is a strict ceiling for
targets passing the pointwise comparison with these weights. The certified
target lies strictly below that zero. This test establishes no optimum,
improvement of the certified lower bound, or upper bound on Ramsey multiplicity.
-/

noncomputable section
namespace RamseySeven.Remarks.UnequalSample
open Mark Mark.Frontier

def X : Point :=
  let d : ℝ := 4534 / 10000
  ⟨d, d, d * (4546 / 10000)⟩

def Y : Point :=
  let d := 1 - X.d
  ⟨d, d, d * (5025 / 10000)⟩

theorem admissible : Allowed X ∧ Allowed Y ∧ X.d ≤ 1 / 2 ∧ Y.d = 1 - X.d := by
  norm_num [Allowed, Inside, Y, X]

/- Each field is a 96-bit word biased by 2^95. Read only the coefficients
used by the cubic, the affine term, the quartics and the offset. -/
private theorem fields :
    ticket.b 144 = 0x7fffffffffd52caf09a2b980 - 0x800000000000000000000000 ∧
    ticket.b 145 = 0x80000000018f2084bd583c00 - 0x800000000000000000000000 ∧
    ticket.b 146 = 0x7ffffffffffab0964c55a400 - 0x800000000000000000000000 ∧
    ticket.b 147 = 0x7ffffffffc252c49a6028400 - 0x800000000000000000000000 ∧
    ticket.b 148 = 0x7ffffffffe044cf94f4cfd00 - 0x800000000000000000000000 ∧
    ticket.b 149 = 0x800000000073cdea79ba0180 - 0x800000000000000000000000 ∧
    ticket.b 150 = 0x8000000004dcd8f7425d7980 - 0x800000000000000000000000 ∧
    ticket.b 151 = 0x8000000002e3946615e3cb00 - 0x800000000000000000000000 ∧
    ticket.b 152 = 0x8000000003824c6203a7be80 - 0x800000000000000000000000 ∧
    ticket.b 153 = 0x7fffffffff73006f4ef75780 - 0x800000000000000000000000 ∧
    ticket.b 154 = 0x8000000002b9b2f6b03fd700 - 0x800000000000000000000000 ∧
    ticket.b 175 = 0x7ffffffffeb5572770685680 - 0x800000000000000000000000 ∧
    ticket.b 176 = 0x7ffffffffeb557106deb4000 - 0x800000000000000000000000 ∧
    ticket.b 190 = 0x7ffffff8581f2c5aad36bc00 - 0x800000000000000000000000 ∧
    ticket.b 191 = 0x8000000129c77e3372a70d80 - 0x800000000000000000000000 ∧
    ticket.b 192 = 0x7ffffffe3df3cac8f501dc00 - 0x800000000000000000000000 ∧
    ticket.b 193 = 0x80000004c21756b45b463180 - 0x800000000000000000000000 ∧
    ticket.b 194 = 0x7ffffffaffd0e634d7013980 - 0x800000000000000000000000 ∧
    ticket.b 195 = 0x800000014231a7f997f92380 - 0x800000000000000000000000 ∧
    ticket.b 196 = 0x7ffffffaef0aad097c0b4d80 - 0x800000000000000000000000 ∧
    ticket.b 197 = 0x8000000506204f8cbbbfed80 - 0x800000000000000000000000 ∧
    ticket.b 198 = 0x800000039b2956d167aa7600 - 0x800000000000000000000000 ∧
    ticket.b 199 = 0x7ffffffba9a5a2f4eac7bd80 - 0x800000000000000000000000 ∧
    ticket.b 200 = 0x8000000079b56104f90c3800 - 0x800000000000000000000000 ∧
    ticket.b 201 = 0x80000002d748022bf077a980 - 0x800000000000000000000000 ∧
    ticket.b 202 = 0x7ffffff7eeb02feb55f68900 - 0x800000000000000000000000 ∧
    ticket.b 203 = 0x7ffffffd77ed86fd5b4fcf80 - 0x800000000000000000000000 ∧
    ticket.b 204 = 0x8000000bedad1d9aa1950880 - 0x800000000000000000000000 ∧
    ticket.b 205 = 0x80000007bfd2fc656a8f2f80 - 0x800000000000000000000000 ∧
    ticket.b 206 = 0x7ffffffdfbb5d002b1b7a380 - 0x800000000000000000000000 ∧
    ticket.b 207 = 0x80000001ece591030fd79200 - 0x800000000000000000000000 ∧
    ticket.b 208 = 0x7ffffffe3032a2611eb9f000 - 0x800000000000000000000000 ∧
    ticket.b 209 = 0x80000003b7cf0b84cb998f00 - 0x800000000000000000000000 ∧
    ticket.b 210 = 0x7ffffffe98ed78588351cd80 - 0x800000000000000000000000 ∧
    ticket.b 211 = 0x8000000094873306c8259680 - 0x800000000000000000000000 ∧
    ticket.b 212 = 0x7ffffffc949a37c3394bfa00 - 0x800000000000000000000000 ∧
    ticket.b 213 = 0x80000002324180f4f4da1080 - 0x800000000000000000000000 ∧
    ticket.b 214 = 0x7fffffff2c2632737f7feb00 - 0x800000000000000000000000 ∧
    ticket.b 215 = 0x8000000224b6cf9503e0f700 - 0x800000000000000000000000 ∧
    ticket.b 216 = 0x7ffffffc5ddde15648dc9800 - 0x800000000000000000000000 ∧
    ticket.b 217 = 0x800000052561271a14d28800 - 0x800000000000000000000000 ∧
    ticket.b 218 = 0x7ffffff99ce521d36364bf80 - 0x800000000000000000000000 ∧
    ticket.b 219 = 0x800000040f387f7de4d92d80 - 0x800000000000000000000000 ∧
    ticket.b 220 = 0x80000000091e52815232f080 - 0x800000000000000000000000 ∧
    ticket.b 221 = 0x7fffffffe1d3b33a49558980 - 0x800000000000000000000000 ∧
    ticket.b 222 = 0x7fffffffdf66b5ae21de0380 - 0x800000000000000000000000 ∧
    ticket.b 223 = 0x7fffffffc9f582b4b2595f80 - 0x800000000000000000000000 ∧
    ticket.b 224 = 0x80000002514f787f45e19800 - 0x800000000000000000000000 ∧
    ticket.b 225 = 0x7ffffffe55ec7e41cadde580 - 0x800000000000000000000000 ∧
    ticket.b 226 = 0x8000000125e6217e610a5880 - 0x800000000000000000000000 ∧
    ticket.b 227 = 0x7ffffff930e86638b87db680 - 0x800000000000000000000000 ∧
    ticket.b 228 = 0x800000051ff914486586a080 - 0x800000000000000000000000 ∧
    ticket.b 229 = 0x8000000149018e7b1e735c80 - 0x800000000000000000000000 ∧
    ticket.b 230 = 0x7fffffff0cbc19f3091f9900 - 0x800000000000000000000000 ∧
    ticket.b 231 = 0x80000004ab5a3a50b2b76280 - 0x800000000000000000000000 ∧
    ticket.b 232 = 0x7fffffff1b90591782e4f500 - 0x800000000000000000000000 ∧
    ticket.b 233 = 0x7ffffff8d06d448373e74480 - 0x800000000000000000000000 ∧
    ticket.b 234 = 0x800000036c4352387ac71700 - 0x800000000000000000000000 ∧
    ticket.b 235 = 0x800000000379746911df2d00 - 0x800000000000000000000000 ∧
    ticket.b 236 = 0x800000000000268b03ad5200 - 0x800000000000000000000000 := by
  repeat' apply And.intro
  all_goals rfl

/-- Store the rational normal form together with the equality that produced it. -/
private def evaluated {x y : ℝ} (h : x = y) : {z : ℝ // x = z} := ⟨y, h⟩

private def pX : {v : ℝ // polynomial ticket X = v} := by
  apply evaluated
  conv_lhs => norm_num [polynomial, Point.h, X, fields]

private def bX : {v : ℝ // beta ticket X = v} := by
  apply evaluated
  conv_lhs => norm_num [beta, X, fields]

private def wX : {v : ℝ // weight ticket X = v} := by
  apply evaluated
  conv_lhs => norm_num [weight, form, Point.h, X, fields]

private def oX : {v : ℝ // offset ticket X = v} := by
  apply evaluated
  conv_lhs => norm_num [offset, moments, M₀, M₁, form, Point.n, Point.h, X, fields]

private def pY : {v : ℝ // polynomial ticket Y = v} := by
  apply evaluated
  conv_lhs => norm_num [polynomial, Point.h, Y, X, fields]

private def bY : {v : ℝ // beta ticket Y = v} := by
  apply evaluated
  conv_lhs => norm_num [beta, Y, X, fields]

private def wY : {v : ℝ // weight ticket Y = v} := by
  apply evaluated
  conv_lhs => norm_num [weight, form, Point.h, Y, X, fields]

private def oY : {v : ℝ // offset ticket Y = v} := by
  apply evaluated
  conv_lhs => norm_num [offset, moments, M₀, M₁, form, Point.n, Point.h, Y, X, fields]

/-- Compare all six bills at the actual costs. The rate-independent summand
in `floorCost` and its nonnegative multiplier of the bill preserve this order. -/
def Lowest (Z : Point) (r : Rate) : Prop :=
  r ∈ lines ∧ ∀ s ∈ lines,
    bill denominator r (polynomial ticket Z) (Z.a ^ 2 * beta ticket Z) ≤
    bill denominator s (polynomial ticket Z) (Z.a ^ 2 * beta ticket Z)

def rateX : {r : Rate // Lowest X r} := by
  refine ⟨(0, 403482946251000), ?_⟩
  refine ⟨by decide, ?_⟩
  rw [pX.2, bX.2]
  norm_num [lines, List.forall_mem_cons, bill, denominator, pX, bX, evaluated, X]

def rateY : {r : Rate // Lowest Y r} := by
  refine ⟨(0, 403482946251000), ?_⟩
  refine ⟨by decide, ?_⟩
  rw [pY.2, bY.2]
  norm_num [lines, List.forall_mem_cons, bill, denominator, pY, bY, evaluated, Y, X]

/-- Both weighted contributions at target zero. -/
def intercept : {v : ℝ // X.d * floorCost ticket denominator rateX.1 X +
    Y.d * floorCost ticket denominator rateY.1 Y = v} := by
  apply evaluated
  conv_lhs =>
    unfold floorCost
    rw [wX.2, pX.2, bX.2, wY.2, pY.2, bY.2]
    norm_num [bill, denominator, rateX, rateY, pX, bX, wX, pY, bY, wY, evaluated, Point.h, Y, X]

/-- The two offsets include the terms in `Point.n`, namely degree squared
minus common mass, separately on the two sides. -/
def slope : {v : ℝ // X.d * offset ticket X + Y.d * offset ticket Y = v} := by
  apply evaluated
  conv_lhs =>
    rw [oX.2, oY.2]
    norm_num [oX, oY, evaluated, Y, X]

theorem slope_neg : slope.1 < 0 := by
  norm_num [slope, evaluated]

/-- The exact rational zero in the target units of `Twins`. -/
def root : {v : ℝ // intercept.1 / (-slope.1) = v} := by
  refine ⟨3818126225758110611876667533774897594998128103570886095872894508952680779585026218805449870896352179 /
    1525145608096106880264686063418642027479381116484375000000000000000000000000000000000000000000000000, ?_⟩
  norm_num [intercept, slope, evaluated]

def sample (c : ℝ) : ℝ :=
  phi ticket denominator c rateX.1 X + phi ticket denominator c rateY.1 Y

theorem affine_sum (c : ℝ) : sample c = intercept.1 + c * slope.1 := by
  rw [← intercept.2, ← slope.2]
  unfold sample phi
  ring

theorem at_root : sample root.1 = 0 := by
  rw [affine_sum, ← root.2, div_neg, neg_mul, div_mul_cancel₀ _ slope_neg.ne, add_neg_cancel]

theorem positive_iff (c : ℝ) : 0 < sample c ↔ c < root.1 := by
  rw [affine_sum, ← root.2, lt_div_iff₀ (neg_pos.mpr slope_neg), mul_neg]
  constructor <;> intro h <;> linarith only [h]

/-- Every target that passes the fixed five-price comparison lies strictly
below the zero, since the test includes both minimizing lines. -/
theorem ceiling {c : ℝ} (ok : Twins ticket denominator lines c) : c < root.1 := by
  obtain ⟨hx, hy, hd, he⟩ := admissible
  exact (positive_iff c).mp (ok X Y hx hy hd he rateX.1 rateX.2.1 rateY.1 rateY.2.1)

/-- The certified target is strictly below this necessary ceiling. -/
theorem target_below : 2503450279 / 10 ^ 9 < root.1 := by
  norm_num [root]

theorem root_range : 250345029 / 10 ^ 8 < root.1 ∧ root.1 < 250345031 / 10 ^ 8 := by
  norm_num [root]

#print axioms X
#print axioms Y
#print axioms admissible
#print axioms fields
#print axioms evaluated
#print axioms pX
#print axioms bX
#print axioms wX
#print axioms oX
#print axioms pY
#print axioms bY
#print axioms wY
#print axioms oY
#print axioms Lowest
#print axioms rateX
#print axioms rateY
#print axioms intercept
#print axioms slope
#print axioms slope_neg
#print axioms root
#print axioms sample
#print axioms affine_sum
#print axioms at_root
#print axioms positive_iff
#print axioms ceiling
#print axioms target_below
#print axioms root_range

end RamseySeven.Remarks.UnequalSample
