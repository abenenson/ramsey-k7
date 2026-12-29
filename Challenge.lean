/- Statement comparison only. The eleven theorem bodies use sorry by design.
   This file is outside the default build and imports no solution code.
   It is a module, like the library, so that Lean records the same data for both. -/
module
public import Mathlib

@[expose] public noncomputable section

namespace Comparison
variable {α : Type} [Fintype α]
/-- After drawing x, weight each possible next label by its edge to x. -/
def pin (W : α → α → ℝ) (p : α → ℝ) (x : α) : α → ℝ := fun y => p y * W x y

/-- Sum clique weights recursively over ordered draws. Repeated labels use the diagonal. -/
def K (W : α → α → ℝ) (p : α → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ x, p x * K W (pin W p x) n

/-- The other colour has complementary edge weights, including on the diagonal. -/
def opp (W : α → α → ℝ) : α → α → ℝ := fun i j => 1 - W i j

/-- Add the clique weights for the two colours. -/
def mono (W : α → α → ℝ) (p : α → ℝ) (n : ℕ) := K W p n + K (opp W) p n
/-- A probability law assigns nonnegative weights summing to one. -/
def Law (p : α → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

namespace Flags
abbrev Graph (I : Type) := I → I → Bool
end Flags

namespace Catalogue
open scoped Classical
variable {α : Type} [Fintype α] {n : ℕ}

def bit (b : α → α → Bool) (i j : α) : ℝ := if b i j then 1 else 0
def Symmetric (b : α → α → Bool) := ∀ i j, b i j = b j i
def uniform (n : ℕ) : Fin n → ℝ := fun _ => 1/n
def sets (n : ℕ) := Finset.powersetCard 7 (Finset.univ : Finset (Fin n))
/-- All distinct pairs in the set have the same colour. Loops play no role. -/
def monoSet (b : Fin n → Fin n → Bool) (s : Finset (Fin n)) : Prop :=
  ∃ t : Bool, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i j = t
/-- The fraction of unordered seven-element subsets that are monochromatic. -/
def density (b : Fin n → Fin n → Bool) : ℝ :=
  ((sets n).filter (monoSet b)).card / (n.choose 7 : ℝ)
/-- The infimum of this fraction over symmetric colourings of order n. -/
def minimum (n : ℕ) : ℝ :=
  sInf {r | ∃ b : Fin n → Fin n → Bool, Symmetric b ∧ r = density b}

/-- Monochromatic probabilities for seven independent uniform draws from finite models. -/
def models : Set ℝ :=
  {r | ∃ m : ℕ, 0 < m ∧ ∃ b : Flags.Graph (Fin m), Symmetric b ∧ r = mono (bit b) (uniform m) 7}
/-- Take the infimum over all nonempty uniform finite models. -/
def c7 := sInf models

end Catalogue
end Comparison

namespace RamseySeven
open Comparison Comparison.Catalogue Filter
open scoped Topology

def c₇ : ℝ := Comparison.Catalogue.c7
def fraction {n : ℕ} (colour : Fin n → Fin n → Bool) : ℝ := Comparison.Catalogue.density colour
def graphMinimum (n : ℕ) := Comparison.Catalogue.minimum n

/-- The probability that seven independent uniform draws give distinct labels. -/
def distinctWeight (n : ℕ) : ℝ := (n.descFactorial 7 : ℝ) / n^7
/-- Union bound over 21 colliding pairs when each loop takes a minority colour. -/
def loopLoss (n : ℕ) : ℝ := 21/n * ((((n+1)/2 : ℕ) : ℝ)/n)^5

theorem convergence : Tendsto graphMinimum atTop (𝓝 c₇) ∧
    ∀ n : ℕ, 7 ≤ n → c₇ - 21/n ≤ graphMinimum n ∧ graphMinimum n ≤ c₇ := by sorry

namespace Short

theorem iid {n : ℕ} (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i)
    (p : Fin n → ℝ) (hp : Law p) : 2490698938 / 10^17 < Comparison.mono (Comparison.Catalogue.bit b) p 7 := by sorry

theorem lower : 2490698938 / 10^17 ≤ c₇ := by sorry

theorem finite {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i) :
    2490698938 / 10^17 - 21/n ≤ fraction b := by sorry

theorem strict : 2490698938 / 10^17 < c₇ := by sorry

theorem refined {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i) :
    2490698938 / 10^17 < distinctWeight n * fraction b + loopLoss n := by sorry

end Short

namespace Frontier

theorem iid {n : ℕ} (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i)
    (p : Fin n → ℝ) (hp : Law p) : 2503450279 / 10^17 < Comparison.mono (Comparison.Catalogue.bit b) p 7 := by sorry

theorem lower : 2503450279 / 10^17 ≤ c₇ := by sorry

theorem finite {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i) :
    2503450279 / 10^17 - 21/n ≤ fraction b := by sorry

theorem strict : 2503450279 / 10^17 < c₇ := by sorry

theorem refined {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i) :
    2503450279 / 10^17 < distinctWeight n * fraction b + loopLoss n := by sorry

end Frontier

end RamseySeven
end
