import RamseySeven.FrontierQuart0
import RamseySeven.FrontierQuart1
import RamseySeven.FrontierQuart2
import RamseySeven.FrontierQuart3
import RamseySeven.FrontierQuart4
import RamseySeven.FrontierQuart5
import RamseySeven.FrontierQuart6
import RamseySeven.FrontierQuart7
import RamseySeven.FrontierQuart8
import RamseySeven.FrontierQuart9
import RamseySeven.FrontierQuart10
import RamseySeven.FrontierQuart11
import RamseySeven.FrontierQuart12
import RamseySeven.FrontierQuart13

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
