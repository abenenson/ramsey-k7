import RamseySeven

/-! # Check the statements directly from the public import -/
noncomputable section
open RamseySeven Comparison Comparison.Catalogue Filter
open scoped Classical Topology

example : 2490698938 / 10^17 ≤ c₇ := Short.lower

example : 2503450279 / 10^17 ≤ c₇ := Frontier.lower

example {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool)
    (hb : ∀ i j, b i j = b j i) :
    2490698938 / 10^17 - 21/n ≤ fraction b := Short.finite hn b hb

example : Tendsto graphMinimum atTop (𝓝 c₇) := convergence.1

example {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool)
    (hb : ∀ i j, b i j = b j i) :
    2503450279 / 10^17 - 21/n ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 7).filter fun s =>
        ∃ t : Bool, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i j = t).card / (n.choose 7 : ℝ) := by
  have h := Frontier.finite hn b hb
  unfold fraction density Comparison.Catalogue.sets monoSet at h
  convert h using 1
  congr 4

-- Coincident draws with zero probability on the second label.
example (b : Fin 2 → Fin 2 → Bool) (hb : ∀ i j, b i j = b j i) :
    2503450279 / 10^17 < mono (bit b) (fun i => if i = 0 then 1 else 0) 7 := by
  apply Frontier.iid _ hb
  exact ⟨fun i => by dsimp; split <;> norm_num,by simp⟩

example : 2503450279 / 10^17 < c₇ := Frontier.strict
example : 2490698938 / 10^17 < c₇ := Short.strict

example {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool)
    (hb : ∀ i j, b i j = b j i) :
    2503450279 / 10^17 < (n.descFactorial 7 : ℝ) / n^7 * fraction b +
      21/n * ((((n+1)/2 : ℕ) : ℝ)/n)^5 :=
  Frontier.refined hn b hb

example {n : ℕ} (hn : 7 ≤ n) (b : Fin n → Fin n → Bool)
    (hb : ∀ i j, b i j = b j i) :
    2490698938 / 10^17 < distinctWeight n * fraction b + loopLoss n :=
  Short.refined hn b hb

example (n : ℕ) : graphMinimum n =
    sInf {r : ℝ | ∃ b : Fin n → Fin n → Bool,
      (∀ i j, b i j = b j i) ∧ r = fraction b} := rfl

example {n : ℕ} (hn : 7 ≤ n) :
    c₇ - 21 / (n : ℝ) ≤ graphMinimum n ∧ graphMinimum n ≤ c₇ :=
  convergence.2 n hn

example {n : ℕ} (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i)
    (p : Fin n → ℝ) (hp : Law p) :
    2503450279 / 10^17 < mono (bit b) p 7 :=
  Frontier.iid b hb p hp

example {n : ℕ} (b : Fin n → Fin n → Bool) (hb : ∀ i j, b i j = b j i)
    (p : Fin n → ℝ) (hp : Law p) :
    2490698938 / 10^17 < mono (bit b) p 7 :=
  Short.iid b hb p hp
