import RamseySeven.Comparison.Conclusion
import RamseySeven.TwoPrice.Marked

/-! # Obligations for the two-price bound -/

noncomputable section
namespace RamseySeven.Mark.Short
open Comparison Catalogue Sampling

theorem reduction (done : Segment Base.test 0 6178) (qt : Quartic ticket)
    (sg : Signs ticket) (ok : Twins ticket denominator lines (2490698938 / 10^9)) :
    Exclusion (2490698938 / 10^17) := by
  have q {m : Nat} {b : Fin m → Fin m → Bool} (hb : Symmetric b) :
      market b denominator lines := by
    obtain ⟨a,b',d⟩ := Base.consequence done hb
    exact ⟨pays (bit_kernel hb) a b',d⟩
  have h : Marked ticket := fun hp hb st => lower hp hb st
  rw [show (2490698938 : ℝ) / 10^17 = (2490698938 / 10^9) / 10^8 by norm_num]
  exact conclusion done q h qt sg ok (by norm_num)

end RamseySeven.Mark.Short
