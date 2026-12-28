import RamseySeven.Certificates.Base.BaseTest
import RamseySeven.Certificates.Next.NextRows

/-! # Three further prices on the same rooted flag layout -/

noncomputable section
namespace RamseySeven.Next
open Lookup

def prices (g w : Nat) :=
  price g w 0 3503 611999 && price g w 1 16000 1619999 && price g w 2 10000 1347999

def checkPair (g : Nat) :=
  let u := inverseMask g
  prices g (charge lookup scheme g) && prices u (charge lookup scheme u)

def test (i : Nat) := forceMask checkPair (mask i)

end RamseySeven.Next
