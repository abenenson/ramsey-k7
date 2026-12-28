import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart0
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart1
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart2
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart3
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart4
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart5
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart6
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart7
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart8
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart9
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart10
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart11
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart12
import RamseySeven.Certificates.FivePrice.Quartic.Batches.Quart13

noncomputable section
namespace RamseySeven.Poly.Frontier
open Mark Mark.Frontier

theorem quartic : Quartic ticket := by
  apply quartic_of_whole
  intro j i h
  unfold feasible at h
  have cases : (j = 0 ∧ i = 0) ∨
      (j = 1 ∧ i = 0) ∨
      (j = 1 ∧ i = 1) ∨
      (j = 2 ∧ i = 0) ∨
      (j = 2 ∧ i = 1) ∨
      (j = 3 ∧ i = 0) ∨
      (j = 3 ∧ i = 1) ∨
      (j = 4 ∧ i = 0) ∨
      (j = 4 ∧ i = 1) ∨
      (j = 5 ∧ i = 0) ∨
      (j = 5 ∧ i = 1) ∨
      (j = 6 ∧ i = 0) ∨
      (j = 6 ∧ i = 1) ∨
      (j = 7 ∧ i = 1) := by omega
  rcases cases with ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
  · exact cell7
  · exact cell8
  · exact cell9
  · exact cell10
  · exact cell11
  · exact cell12
  · exact cell13

end RamseySeven.Poly.Frontier
