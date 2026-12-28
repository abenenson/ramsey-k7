import RamseySeven.Certificates.FivePrice.Marked.MarkJoin
import RamseySeven.Certificates.Contexts.MotionJoin
import RamseySeven.Marked.Symmetry

/-! # The five-price marked inequality -/

noncomputable section
namespace RamseySeven.Mark.Frontier
open Comparison Catalogue Flags Sampling
set_option maxHeartbeats 8000000

theorem paired : PairOK ticket := by
  unfold PairOK
  decide +kernel

theorem balanced : Balanced ticket := by
  unfold Balanced
  decide +kernel

theorem lower {α : Type} [Fintype α] {b : Graph α} {p : α → ℝ}
    (hp : Law p) (hb : Symmetric b) (st : Stationary (bit b) p) :
    H ticket p b + H ticket p (inv b) + mono (bit b) p 7 * (ticket.b 236 : ℝ) ≤
      clique b p (move ticket p b) + clique (inv b) p (move ticket p (inv b)) :=
  marked hp hb st ticket paired balanced
    (score_nonneg hp hb doneMotion doneFrontierMark)
    (score_nonneg hp (flip_sym hb) doneMotion doneFrontierMark)

end RamseySeven.Mark.Frontier
