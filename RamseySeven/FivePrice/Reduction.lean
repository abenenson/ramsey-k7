import RamseySeven.Certificates.Next.NextBounds
import RamseySeven.FivePrice.Prices
import RamseySeven.Comparison.Conclusion
import RamseySeven.FivePrice.Marked

/-! # Obligations for the five-price bound -/

noncomputable section
namespace RamseySeven.Mark.Frontier
open Comparison Catalogue Sampling

theorem reduction (done : Segment Base.test 0 6178)
    (more : Segment Next.test 0 6178) (qt : Quartic ticket)
    (sg : Signs ticket) (ok : Twins ticket denominator lines (2503450279 / 10^9)) :
    Exclusion (2503450279 / 10^17) := by
  have q {m : Nat} {b : Fin m → Fin m → Bool} (hb : Symmetric b) :
      market b denominator lines := by
    obtain ⟨a,b',d⟩ := Base.consequence done hb
    obtain ⟨e,f,g⟩ := Next.consequence more hb
    exact ⟨pays (bit_kernel hb) a e b' g f,d⟩
  have h : Marked ticket := fun hp hb st => lower hp hb st
  rw [show (2503450279 : ℝ) / 10^17 = (2503450279 / 10^9) / 10^8 by norm_num]
  exact conclusion done q h qt sg ok (by norm_num)

end RamseySeven.Mark.Frontier
