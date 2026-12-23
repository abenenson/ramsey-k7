import RamseySeven.ShortQuart0
import RamseySeven.ShortQuart1
import RamseySeven.ShortQuart2
import RamseySeven.ShortQuart3
import RamseySeven.ShortQuart4
import RamseySeven.ShortQuart5
import RamseySeven.ShortQuart6
import RamseySeven.ShortQuart7
import RamseySeven.ShortQuart8
import RamseySeven.ShortQuart9
import RamseySeven.ShortQuart10
import RamseySeven.ShortQuart11
import RamseySeven.ShortQuart12
import RamseySeven.ShortQuart13

noncomputable section
namespace RamseySeven.Poly.Short
open Mark Mark.Short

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

end RamseySeven.Poly.Short
