module
public import RamseySeven.Sampling.Degree
public import RamseySeven.Sampling.Limit89

/-! # Reduction to stationary finite laws

The finite minimum graphMinimum n uses unordered seven-sets. We define c₇ as
the infimum over finite uniform iid models and prove that graphMinimum tends
to c₇. We allow arbitrary diagonals, since an injective tuple has distinct labels.
-/

@[expose] public noncomputable section
namespace RamseySeven
open Comparison Comparison.Sampling Comparison.Catalogue Filter
open scoped Topology

/-- The limiting minimum fraction of monochromatic seven-sets. -/
def c₇ : ℝ := Comparison.Catalogue.c7

/-- The proportion of unordered seven-sets that have a constant edge colour. -/
def fraction {n : ℕ} (colour : Fin n → Fin n → Bool) : ℝ := density colour

/-- The infimum of the monochromatic fraction among two-colourings of order n. -/
def graphMinimum (n : ℕ) := minimum n

/-- The finite minima converge, with a one-sided error of at most 21/n. -/
theorem convergence : Tendsto graphMinimum atTop (𝓝 c₇) ∧
    ∀ n : ℕ, 7 ≤ n → c₇ - 21/n ≤ graphMinimum n ∧ graphMinimum n ≤ c₇ :=
  ⟨Comparison.Catalogue.limit, fun _ hn => sandwiched hn⟩

/-- The contradiction to check after minimizing over all label weights. -/
def Exclusion (L : ℝ) : Prop :=
  ∀ (n : ℕ) (b : Fin n → Fin n → Bool), Comparison.Catalogue.Symmetric b →
    ∀ p : Fin n → ℝ, Law p → Stationary (bit b) p → mono (bit b) p 7 ≤ L → False

/-- A statement at stationary laws applies to every finite law. -/
theorem Exclusion.iid {L : ℝ} (ex : Exclusion L) {n : ℕ} {b : Fin n → Fin n → Bool}
    (hb : Comparison.Catalogue.Symmetric b) {p : Fin n → ℝ} (hp : Law p) :
    L < mono (bit b) p 7 := by
  obtain ⟨q,hq,hm⟩ := minimizer (bit b) 7 hp
  have st := stationary_of_minimum (bit_kernel hb) hq hm
  exact lt_of_not_ge fun h => ex n b hb q hq st ((hm p hp).trans h)

/-- Convert a stationary exclusion to an actual lower bound on Ramsey multiplicity. -/
theorem Exclusion.bound {L : ℝ} (ex : Exclusion L) : L ≤ c₇ := by
  refine le_csInf (s := models) ⟨_,1,by decide,(fun _ _ => true),fun _ _ => rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,b,hb,rfl⟩
  exact (ex.iid hb (uniform_law hn)).le

/-- Convert any lower bound on the limit to a bound for every finite colouring. -/
theorem finite_of_bound {L : ℝ} (h : L ≤ c₇) {n : ℕ} (hn : 7 ≤ n)
    (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i) :
    L - 21/n ≤ fraction b :=
  (sub_le_sub h le_rfl).trans (((convergence.2 n hn).1).trans (min_le hb))

end RamseySeven
