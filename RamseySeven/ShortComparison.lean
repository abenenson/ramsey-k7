import RamseySeven.ShortReduction
import RamseySeven.ShortQuartJoin
import RamseySeven.ShortSignG
import RamseySeven.ShortSignP
import RamseySeven.ShortSignB
import RamseySeven.ShortPhi0
import RamseySeven.ShortPhi1
import RamseySeven.ShortPhi2
import RamseySeven.ShortPhi3
import RamseySeven.ShortPhi4
import RamseySeven.ShortPhi5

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
