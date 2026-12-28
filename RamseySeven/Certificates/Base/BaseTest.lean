import RamseySeven.OrderEight.Lookup.Geometry
import RamseySeven.Certificates.Base.BaseRows
import RamseySeven.OrderEight.Coverage.PairMasks

/-! # Two prices and the reflected sextic on a pair of hosts -/

noncomputable section
namespace RamseySeven
open Lookup Gram

def inverseMask (g : Nat) := Nat.xor g 268435455

def price (g w lane : Nat) (q b : Int) :=
  decide (40320 * 10^12 * b ≤
    (monoCount g sets5 : Int) * 720 * 10^22 +
    (monoCount (inverseMask g) sets7 : Int) * 5040 * 10^19 * q - readLane w lane)

def sextic (g w u : Nat) :=
  decide ((33123924116 : Int) * 40320 * 10^9 ≤
    ((monoCount g sets6 + monoCount (inverseMask g) sets6 : Nat) : Int) * 1440 * 10^24 -
      readLane w 2 - readLane u 2)

def forceMask (f : Nat → Bool) (g : Nat) :=
  Nat.rec (motive := fun _ => Bool) false (fun i _ => f i) (Nat.add g 1)

def Segment (f : Nat → Bool) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → f i = true

theorem Segment.join {f : Nat → Bool} {a b c : Nat} (h : Segment f a b) (g : Segment f b c) :
    Segment f a c := by
  intro i hi hj
  rcases Nat.lt_or_ge i b with l|l
  · exact h i hi l
  exact g i l hj

theorem Segment.unit {f : Nat → Bool} {a : Nat} (h : f a = true) : Segment f a (a+1) := by
  intro i hi hj
  rwa [show i = a by omega]

namespace Base

def prices (g w : Nat) := price g w 0 2113 387499 && price g w 1 6000 956999

def checkPair (g : Nat) :=
  let w := charge lookup scheme g
  let u := charge lookup scheme (inverseMask g)
  prices g w && prices (inverseMask g) u && sextic g w u

def test (i : Nat) := forceMask checkPair (mask i)

end Base
end RamseySeven
