import RamseySeven.FrontierReduction
import RamseySeven.FrontierQuartJoin
import RamseySeven.FrontierSignG
import RamseySeven.FrontierSignP
import RamseySeven.FrontierSignB
import RamseySeven.FrontierPhi0
import RamseySeven.FrontierPhi1
import RamseySeven.FrontierPhi2
import RamseySeven.FrontierPhi3
import RamseySeven.FrontierPhi4
import RamseySeven.FrontierPhi5
import RamseySeven.FrontierPhi6
import RamseySeven.FrontierPhi7
import RamseySeven.FrontierPhi8
import RamseySeven.FrontierPhi9
import RamseySeven.FrontierPhi10
import RamseySeven.FrontierPhi11

/-! # Continuous comparison for the five-price certificate -/

noncomputable section
namespace RamseySeven.Poly.Frontier
open Mark Mark.Frontier

theorem signs_ok : Signs ticket := signs ticket positiveG positiveP positiveB

theorem twins_ok : Twins ticket denominator lines (2503450279 / 10^9) := by
  apply twins ticket (c := 2503450279) (by decide) lines shared
  intro r hr
  simp only [lines,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> intro side <;> cases side
  · exact term0
  · exact term6
  · exact term1
  · exact term7
  · exact term2
  · exact term8
  · exact term3
  · exact term9
  · exact term4
  · exact term10
  · exact term5
  · exact term11

end RamseySeven.Poly.Frontier
