import RamseySeven.OrderEight.Lookup.Lookup
import RamseySeven.OrderEight.Gram.Aggregate

/-! # Simultaneous evaluation of the three weighted sums on a host -/

noncomputable section
namespace RamseySeven.Lookup
open Gram

abbrev Family := Nat → {t : Tables // verified t = true}

/-- Bit planes describe the effect of each of the 28 edges on all splits. -/
structure Plan where
  layout : Layout
  planes : Nat → Nat

def scatter (g : Nat) (p : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 fun i z =>
    Nat.lor z (Nat.mul (p i) (field g 1 1 i))

def proj (g : Nat) (p : Plan) :=
  field (scatter g p.planes 28) 64 0xffffffffffffffff

def valueAt (fs : Family) (b i j : Nat) :=
  canon (fun u => (fs u).val.item i j) b

def select (l : Layout) (r : Nat) := field l.header 40 0xffffffffff r

def contribution (fs : Family) (l : Layout) (d a b : Nat) :=
  over (fun i =>
    let x := subst l (Nat.add i (start d))
    valueAt fs (block d) (remap x a) (remap x b)) (count d)

def projected (fs : Family) (l : Layout) (v : Nat) :=
  contribution fs l (select l (Nat.shiftRight v 18))
    (Nat.land v 511) (Nat.land (Nat.shiftRight v 9) 511)

def combined (fs : Family) (p : Plan) (g : Nat) :=
  over (fun i => canon (projected fs p.layout) (proj g p i)) p.layout.splits.length

structure Scheme where
  two : Plan
  four : Plan
  six : Plan

def charge (fs : Family) (s : Scheme) (g : Nat) :=
  Nat.add (Nat.mul 72 (combined fs s.two g))
    (Nat.add (Nat.mul 8 (combined fs s.four g)) (Nat.mul 2 (combined fs s.six g)))

def monoCount (g : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun m _ z => Nat.add (Nat.sub 1 (Nat.sub m (Nat.land g m))) z)

end RamseySeven.Lookup
