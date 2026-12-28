import RamseySeven.TwoPrice.Reduction
import RamseySeven.Certificates.TwoPrice.Quartic.QuartJoin
import RamseySeven.Certificates.TwoPrice.Signs.SignG
import RamseySeven.Certificates.TwoPrice.Signs.SignP
import RamseySeven.Certificates.TwoPrice.Signs.SignB
import RamseySeven.Certificates.TwoPrice.Degrees.Pieces.Phi0
import RamseySeven.Certificates.TwoPrice.Degrees.Pieces.Phi1
import RamseySeven.Certificates.TwoPrice.Degrees.Pieces.Phi2
import RamseySeven.Certificates.TwoPrice.Degrees.Pieces.Phi3
import RamseySeven.Certificates.TwoPrice.Degrees.Pieces.Phi4
import RamseySeven.Certificates.TwoPrice.Degrees.Pieces.Phi5

/-! # Continuous comparison for the two-price certificate -/

noncomputable section
namespace RamseySeven.Poly.Short
open Mark Mark.Short

theorem signs_ok : Signs ticket := signs ticket positiveG positiveP positiveB

theorem twins_ok : Twins ticket denominator lines (2490698938 / 10^9) := by
  apply twins ticket (c := 2490698938) (by decide) lines shared
  intro r hr
  simp only [lines,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> intro side <;> cases side
  · exact term0
  · exact term3
  · exact term1
  · exact term4
  · exact term2
  · exact term5

end RamseySeven.Poly.Short
