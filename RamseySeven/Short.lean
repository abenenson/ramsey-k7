import RamseySeven.Sampling.Minority
import RamseySeven.Sampling.UniformSlack
import RamseySeven.TwoPrice.Comparison
import RamseySeven.Certificates.Base.BaseJoin

/-! # Ramsey multiplicity of seven-cliques from two prices -/

noncomputable section
namespace RamseySeven.Short
open Comparison Comparison.Catalogue

/-- Exclude every stationary finite law at or below the two-price threshold. -/
theorem exclusion : Exclusion (2490698938 / 10^17) :=
  Mark.Short.reduction Base.allPairs Poly.Short.quartic Poly.Short.signs_ok Poly.Short.twins_ok

/-- Independent sampling, with replacement and arbitrary diagonal colours. -/
theorem iid {n : ℕ} (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i)
    (p : Fin n → ℝ) (hp : Law p) : 2490698938 / 10^17 < mono (bit b) p 7 :=
  exclusion.iid hb hp

/-- The two-price lower bound on the limiting monochromatic fraction. -/
theorem lower : 2490698938 / 10^17 ≤ c₇ := exclusion.bound

/-- Every two-colouring satisfies the two-price bound up to collision error. -/
theorem finite {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i) :
    2490698938 / 10^17 - 21/n ≤ fraction b :=
  finite_of_bound lower hn b hb

open Mark Mark.Short Comparison.Sampling in
/-- A single increase in the target survives the infimum over orders. -/
theorem strict : 2490698938 / 10^17 < c₇ := by
  obtain ⟨u,hu,cap,ok⟩ := Poly.Short.twins_ok.raise (by norm_num)
  have q {m : Nat} {b : Fin m → Fin m → Bool} (hb : Symmetric b) :
      market b denominator lines := by
    obtain ⟨a,b',d⟩ := Base.consequence Base.allPairs hb
    exact ⟨pays (bit_kernel hb) a b',d⟩
  have h : Marked ticket := fun hp hb st => Mark.Short.lower hp hb st
  have bound := (conclusion Base.allPairs q h Poly.Short.quartic
    Poly.Short.signs_ok ok cap).bound
  exact lt_of_lt_of_le (by linarith only [hu]) bound

/-- Strict finite estimate with the minority-loop collision correction. -/
theorem refined {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i) :
    2490698938 / 10^17 < distinctWeight n * fraction b + loopLoss n :=
  exclusion.minority_finite b hn hb

end RamseySeven.Short
