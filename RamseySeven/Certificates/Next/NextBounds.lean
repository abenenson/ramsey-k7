import RamseySeven.Certificates.Base.Bounds
import RamseySeven.Certificates.Next.NextTest

/-! # The remaining three order-eight inequalities -/

noncomputable section
namespace RamseySeven.Next
open Comparison Flags Cover Gram Lookup Sampling

theorem consequence {α : Type} [Fintype α] {b : Graph α}
    (done : Segment test 0 6178) (hb : Catalogue.Symmetric b) :
    Priced (Catalogue.bit b) 3503 611999 ∧ Priced (Catalogue.bit b) 16000 1619999 ∧
      Priced (Catalogue.bit b) 10000 1347999 := by
  have checks (i : Nat) (hi : i < 6178) : checkPair (mask i) = true := done i (Nat.zero_le _) hi
  simp only [checkPair,prices,Bool.and_eq_true] at checks
  refine ⟨price_pair (fs := lookup) (c := Tables.xs) (j := 0)
      (fun _ hg => (charge_spec _ hg).1) hb ?_,
    price_pair (fs := lookup) (c := Tables.ys) (j := 1)
      (fun _ hg => (charge_spec _ hg).2.1) hb ?_,
    price_pair (fs := lookup) (c := Tables.zs) (j := 2)
      (fun _ hg => (charge_spec _ hg).2.2) hb ?_⟩
  · exact fun i hi => ⟨(checks i hi).1.1.1,(checks i hi).2.1.1⟩
  · exact fun i hi => ⟨(checks i hi).1.1.2,(checks i hi).2.1.2⟩
  · exact fun i hi => ⟨(checks i hi).1.2,(checks i hi).2.2⟩

end RamseySeven.Next
