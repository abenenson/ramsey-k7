import RamseySeven.OrderEight.Lookup.Column
import RamseySeven.OrderEight.Lookup.Geometry
import RamseySeven.OrderEight.Coverage.PairCheck

/-! # Verifying all 518 simultaneous projections -/

noncomputable section
namespace RamseySeven.Lookup
open Gram Comparison.Cover
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
set_option Elab.async false

private def inspect (p : Plan) (i : Nat) := basis p (p.split i) i

private theorem accurate {p : Plan} (h : Span (inspect p) 0 p.size) : Accurate p :=
  fun i hi => h i (Nat.zero_le _) hi

private theorem two0 : Span (inspect scheme.two) 0 16 :=
  Span.check (by decide +kernel)

private theorem two16 : Span (inspect scheme.two) 16 32 :=
  Span.check (by decide +kernel)

private theorem two32 : Span (inspect scheme.two) 32 48 :=
  Span.check (by decide +kernel)

private theorem two48 : Span (inspect scheme.two) 48 64 :=
  Span.check (by decide +kernel)

private theorem two64 : Span (inspect scheme.two) 64 80 :=
  Span.check (by decide +kernel)

private theorem two80 : Span (inspect scheme.two) 80 96 :=
  Span.check (by decide +kernel)

private theorem two96 : Span (inspect scheme.two) 96 112 :=
  Span.check (by decide +kernel)

private theorem two112 : Span (inspect scheme.two) 112 128 :=
  Span.check (by decide +kernel)

private theorem two128 : Span (inspect scheme.two) 128 144 :=
  Span.check (by decide +kernel)

private theorem two144 : Span (inspect scheme.two) 144 160 :=
  Span.check (by decide +kernel)

private theorem two160 : Span (inspect scheme.two) 160 176 :=
  Span.check (by decide +kernel)

private theorem two176 : Span (inspect scheme.two) 176 192 :=
  Span.check (by decide +kernel)

private theorem two192 : Span (inspect scheme.two) 192 208 :=
  Span.check (by decide +kernel)

private theorem two208 : Span (inspect scheme.two) 208 224 :=
  Span.check (by decide +kernel)

private theorem two224 : Span (inspect scheme.two) 224 240 :=
  Span.check (by decide +kernel)

private theorem two240 : Span (inspect scheme.two) 240 256 :=
  Span.check (by decide +kernel)

private theorem two256 : Span (inspect scheme.two) 256 272 :=
  Span.check (by decide +kernel)

private theorem two272 : Span (inspect scheme.two) 272 280 :=
  Span.check (by decide +kernel)

theorem twoAccurate : Accurate scheme.two :=
  accurate (Span.join
  (Span.join
  (Span.join
  (Span.join
  two0
  two16)
  (Span.join
  two32
  two48))
  (Span.join
  (Span.join
  two64
  two80)
  (Span.join
  two96
  (Span.join
  two112
  two128))))
  (Span.join
  (Span.join
  (Span.join
  two144
  two160)
  (Span.join
  two176
  two192))
  (Span.join
  (Span.join
  two208
  two224)
  (Span.join
  two240
  (Span.join
  two256
  two272)))))

private theorem four0 : Span (inspect scheme.four) 0 16 :=
  Span.check (by decide +kernel)

private theorem four16 : Span (inspect scheme.four) 16 32 :=
  Span.check (by decide +kernel)

private theorem four32 : Span (inspect scheme.four) 32 48 :=
  Span.check (by decide +kernel)

private theorem four48 : Span (inspect scheme.four) 48 64 :=
  Span.check (by decide +kernel)

private theorem four64 : Span (inspect scheme.four) 64 80 :=
  Span.check (by decide +kernel)

private theorem four80 : Span (inspect scheme.four) 80 96 :=
  Span.check (by decide +kernel)

private theorem four96 : Span (inspect scheme.four) 96 112 :=
  Span.check (by decide +kernel)

private theorem four112 : Span (inspect scheme.four) 112 128 :=
  Span.check (by decide +kernel)

private theorem four128 : Span (inspect scheme.four) 128 144 :=
  Span.check (by decide +kernel)

private theorem four144 : Span (inspect scheme.four) 144 160 :=
  Span.check (by decide +kernel)

private theorem four160 : Span (inspect scheme.four) 160 176 :=
  Span.check (by decide +kernel)

private theorem four176 : Span (inspect scheme.four) 176 192 :=
  Span.check (by decide +kernel)

private theorem four192 : Span (inspect scheme.four) 192 208 :=
  Span.check (by decide +kernel)

private theorem four208 : Span (inspect scheme.four) 208 210 :=
  Span.check (by decide +kernel)

theorem fourAccurate : Accurate scheme.four :=
  accurate (Span.join
  (Span.join
  (Span.join
  four0
  (Span.join
  four16
  four32))
  (Span.join
  (Span.join
  four48
  four64)
  (Span.join
  four80
  four96)))
  (Span.join
  (Span.join
  four112
  (Span.join
  four128
  four144))
  (Span.join
  (Span.join
  four160
  four176)
  (Span.join
  four192
  four208))))

private theorem six0 : Span (inspect scheme.six) 0 16 :=
  Span.check (by decide +kernel)

private theorem six16 : Span (inspect scheme.six) 16 28 :=
  Span.check (by decide +kernel)

theorem sixAccurate : Accurate scheme.six :=
  accurate (Span.join
  six0
  six16)

theorem charge_spec (fs : Family) {g : Nat} (hg : g < 2^28) :
    readLane (charge fs scheme g) 0 = weight fs Tables.xs scheme g ∧
    readLane (charge fs scheme g) 1 = weight fs Tables.ys scheme g ∧
    readLane (charge fs scheme g) 2 = weight fs Tables.zs scheme g :=
  read_charge fs twoAccurate fourAccurate sixAccurate (by decide +kernel) hg

end RamseySeven.Lookup
