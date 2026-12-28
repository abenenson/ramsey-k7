import RamseySeven.FivePrice.Reduction
import RamseySeven.Certificates.FivePrice.Quartic.QuartJoin
import RamseySeven.Certificates.FivePrice.Signs.SignG
import RamseySeven.Certificates.FivePrice.Signs.SignP
import RamseySeven.Certificates.FivePrice.Signs.SignB
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi0
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi1
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi2
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi3
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi4
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi5
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi6
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi7
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi8
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi9
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi10
import RamseySeven.Certificates.FivePrice.Degrees.Pieces.Phi11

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
