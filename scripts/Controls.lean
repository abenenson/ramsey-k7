import RamseySeven
import RamseySeven.TwoPrice.Marked
import RamseySeven.FivePrice.Prices
import RamseySeven.FivePrice.Ticket
import RamseySeven.Certificates.Next.NextTest
import RamseySeven.Comparison.Bernstein.PriceForms
import RamseySeven.Comparison.Quartic.QuarticCheck
import RamseySeven.OrderEight.Transport.Motions
import RamseySeven.OrderEight.Coverage.Early

/-! # Regression checks on damaged proposals and boundary cases -/

noncomputable section
namespace RamseySeven.Controls
open Gram Mark Mark.Short Lookup Poly Grid
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000
set_option Elab.async false

-- Change one Gram table, then replace a factor by a corrupted word.
example : verified { Base.raw4 with matrix := fun i => Base.raw4.matrix i + 1 } = false :=
  by decide +kernel
example : verified { Base.raw13 with xs := [1 <<< 44] } = false := by decide +kernel

example : verified { Next.raw3 with matrix := fun i => Next.raw3.matrix i + 1 } = false :=
  by decide +kernel
example : verified { Next.raw13 with xs := [1 <<< 44] } = false := by decide +kernel

-- No columns or repeated indices can be lost in a relabelling.
example : matchColumns l2 { move2_2 with left := 0 } 0 = false := by decide +kernel
example : matchRows l6 { move6_1 with limit := 0 } 0 = false := by decide +kernel

-- Remove the target deck and perturb a cumulative orbit multiplicity.
example : Comparison.Cover.row 1 0 ⟨0,0⟩ Comparison.Cover.h1_0 = false := by decide +kernel
example : checkEntry (book + 2^21) 0 = false := by decide +kernel
example : cycleTest (fun _ => 0) 1 = false := by decide +kernel

-- Both empty overlap classes occur in the real table.
example : hit (field (raw 0) 3 7) 0 = 0 ∧ hit (field (raw 27455) 3 7) 0 = 7 :=
  by decide +kernel
example : testScore cycles ticket potential 0 && testScore cycles ticket potential 27455 :=
  by decide +kernel

private def dropped (ticket : Ticket) : Ticket :=
  { ticket with factors := fun i => if 18 ≤ i then [] else ticket.factors i }

example : testScore cycles ticket potential 1176 = true := by decide +kernel
example : testScore cycles (dropped ticket) potential 1176 = false := by decide +kernel

example : testScore cycles Frontier.ticket Frontier.potential 1178 = true := by decide +kernel
example : testScore cycles (dropped Frontier.ticket) Frontier.potential 1178 = false :=
  by decide +kernel

-- Reduce the quartic constant by 20000 in the original units. Test at
-- the uniform law on the four possible pairs of incidence bits.
private def reduced (ticket : Ticket) : Ticket :=
  { ticket with b := fun i => ticket.b i - if i = 190 then 20000*420*10^14 else 0 }

private def uniformBox : Box := ⟨lit 1,lit 1,lit 1,lit 1⟩

example : 0 ≤ (compareForm ticket 0 0 (lit 4) uniformBox).calcZ 0 0 0 := by decide +kernel
example : (compareForm (reduced ticket) 0 0 (lit 4) uniformBox).calcZ 0 0 0 < 0 := by decide +kernel

example : 0 ≤ (compareForm Frontier.ticket 0 0 (lit 4) uniformBox).calcZ 0 0 0 :=
  by decide +kernel
example : (compareForm (reduced Frontier.ticket) 0 0 (lit 4) uniformBox).calcZ 0 0 0 < 0 :=
  by decide +kernel

set_option maxHeartbeats 250000
-- Equality at either necessary ceiling already fails strict positivity.
example : ¬ Twins ticket denominator lines
    (11356796333005348128030957 / 4556640643962567680000000) :=
  fun h => lt_irrefl _ (Mark.Short.ceiling h)

example : ¬ Twins Frontier.ticket Frontier.denominator Frontier.lines
    (205765399247789503295917 / 82178346857830400000000) :=
  fun h => lt_irrefl _ (Mark.Frontier.ceiling h)

example : ¬ Twins ticket denominator lines (2700000000 / 10^9) :=
  fun h => (Mark.Short.ceiling h).not_ge (by norm_num)

example : ¬ Twins Frontier.ticket Frontier.denominator Frontier.lines (2700000000 / 10^9) :=
  fun h => (Mark.Frontier.ceiling h).not_ge (by norm_num)

example : ¬ Twins Frontier.ticket (Frontier.denominator * denominator)
    Frontier.reducedLines (2503450279 / 10^9) := Frontier.deletion_fails

-- Quantify over the transfer itself and the real potential.
example (π : Equiv.Perm Context) (h : ∀ i, Obstruction.Same i (π i)) (A : Context → ℝ) :
    ¬ Obstruction.Repair ticket π A := Obstruction.Short.obstruction π h A

example (π : Equiv.Perm Context) (h : ∀ i, Obstruction.Same i (π i)) (A : Context → ℝ) :
    ¬ Obstruction.Repair Frontier.ticket π A := Obstruction.Frontier.obstruction π h A

-- A stationary law can fail the covariance test.
open Variation Variation.Square in
example : Comparison.Sampling.Stationary (Comparison.Catalogue.bit colour) fair ∧
    covariance (Comparison.Catalogue.bit colour) fair alternating < 0 :=
  ⟨stationary,separates⟩

example (Z W : Tensor.Hits) : Tensor.D ∅ Z W = 0 := by simp [Tensor.D]

-- The horizontal segment remains available for zero first cost.
example (y : ℝ) : bill denominator (7860053853769,0) 0 y = 0 := by simp [bill]

example (y : ℝ) : bill Frontier.denominator (3564255601780863,0) 0 y = 0 := by simp [bill]

-- The collision correction is necessary at order seven.
private def star (i j : Fin 7) := i == 0 || j == 0

example : Comparison.Catalogue.Symmetric star := by
  intro i j
  simp [star,Bool.or_comm]

example : ¬ Comparison.Catalogue.monoSet star Finset.univ := by
  rintro ⟨t,h⟩
  have l := h 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
  have r := h 1 (Finset.mem_univ _) 2 (Finset.mem_univ _) (by decide)
  exact (by decide : star 0 1 ≠ star 1 2) (l.trans r.symm)

end RamseySeven.Controls
