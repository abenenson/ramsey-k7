import RamseySeven.OrderEight.Transport.Motions
import RamseySeven.OrderEight.Lookup.Geometry
import RamseySeven.OrderEight.Coverage.PairCheck

/-! # Checking transports of the selector lists and column maps -/

namespace RamseySeven.Lookup
open Comparison.Cover
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem c2_1_0 : Span (matchColumns l2 move2_1) 0 2 := Span.check (by decide +kernel)

private theorem columns2_1 : Span (matchColumns l2 move2_1) 0 2 :=
  c2_1_0

private theorem r2_1_0 : Span (matchRows l2 move2_1) 0 2 := Span.check (by decide +kernel)

private theorem rows2_1 : Span (matchRows l2 move2_1) 0 2 :=
  r2_1_0

theorem cov2_1 : Covariant l2 move2_1 :=
  transport (fun j hj => columns2_1 j (Nat.zero_le _) hj)
    (fun r hr => rows2_1 r (Nat.zero_le _) hr)

private theorem c2_2_0 : Span (matchColumns l2 move2_2) 0 2 := Span.check (by decide +kernel)

private theorem columns2_2 : Span (matchColumns l2 move2_2) 0 2 :=
  c2_2_0

private theorem r2_2_0 : Span (matchRows l2 move2_2) 0 2 := Span.check (by decide +kernel)

private theorem rows2_2 : Span (matchRows l2 move2_2) 0 2 :=
  r2_2_0

theorem cov2_2 : Covariant l2 move2_2 :=
  transport (fun j hj => columns2_2 j (Nat.zero_le _) hj)
    (fun r hr => rows2_2 r (Nat.zero_le _) hr)

private theorem c2_3_0 : Span (matchColumns l2 move2_3) 0 2 := Span.check (by decide +kernel)

private theorem columns2_3 : Span (matchColumns l2 move2_3) 0 2 :=
  c2_3_0

private theorem r2_3_0 : Span (matchRows l2 move2_3) 0 2 := Span.check (by decide +kernel)

private theorem rows2_3 : Span (matchRows l2 move2_3) 0 2 :=
  r2_3_0

theorem cov2_3 : Covariant l2 move2_3 :=
  transport (fun j hj => columns2_3 j (Nat.zero_le _) hj)
    (fun r hr => rows2_3 r (Nat.zero_le _) hr)

private theorem c2_4_0 : Span (matchColumns l2 move2_4) 0 2 := Span.check (by decide +kernel)

private theorem columns2_4 : Span (matchColumns l2 move2_4) 0 2 :=
  c2_4_0

private theorem r2_4_0 : Span (matchRows l2 move2_4) 0 2 := Span.check (by decide +kernel)

private theorem rows2_4 : Span (matchRows l2 move2_4) 0 2 :=
  r2_4_0

theorem cov2_4 : Covariant l2 move2_4 :=
  transport (fun j hj => columns2_4 j (Nat.zero_le _) hj)
    (fun r hr => rows2_4 r (Nat.zero_le _) hr)

private theorem c2_5_0 : Span (matchColumns l2 move2_5) 0 2 := Span.check (by decide +kernel)

private theorem columns2_5 : Span (matchColumns l2 move2_5) 0 2 :=
  c2_5_0

private theorem r2_5_0 : Span (matchRows l2 move2_5) 0 2 := Span.check (by decide +kernel)

private theorem rows2_5 : Span (matchRows l2 move2_5) 0 2 :=
  r2_5_0

theorem cov2_5 : Covariant l2 move2_5 :=
  transport (fun j hj => columns2_5 j (Nat.zero_le _) hj)
    (fun r hr => rows2_5 r (Nat.zero_le _) hr)

private theorem c4_1_0 : Span (matchColumns l4 move4_1) 0 4 := Span.check (by decide +kernel)
private theorem c4_1_4 : Span (matchColumns l4 move4_1) 4 8 := Span.check (by decide +kernel)
private theorem c4_1_8 : Span (matchColumns l4 move4_1) 8 12 := Span.check (by decide +kernel)
private theorem c4_1_12 : Span (matchColumns l4 move4_1) 12 16 := Span.check (by decide +kernel)
private theorem c4_1_16 : Span (matchColumns l4 move4_1) 16 20 := Span.check (by decide +kernel)
private theorem c4_1_20 : Span (matchColumns l4 move4_1) 20 24 := Span.check (by decide +kernel)

private theorem columns4_1 : Span (matchColumns l4 move4_1) 0 24 :=
  (Span.join
    (Span.join
    c4_1_0
    (Span.join
    c4_1_4
    c4_1_8))
    (Span.join
    c4_1_12
    (Span.join
    c4_1_16
    c4_1_20)))

private theorem r4_1_0 : Span (matchRows l4 move4_1) 0 64 := Span.check (by decide +kernel)

private theorem rows4_1 : Span (matchRows l4 move4_1) 0 64 :=
  r4_1_0

theorem cov4_1 : Covariant l4 move4_1 :=
  transport (fun j hj => columns4_1 j (Nat.zero_le _) hj)
    (fun r hr => rows4_1 r (Nat.zero_le _) hr)

private theorem c4_2_0 : Span (matchColumns l4 move4_2) 0 4 := Span.check (by decide +kernel)
private theorem c4_2_4 : Span (matchColumns l4 move4_2) 4 8 := Span.check (by decide +kernel)
private theorem c4_2_8 : Span (matchColumns l4 move4_2) 8 12 := Span.check (by decide +kernel)
private theorem c4_2_12 : Span (matchColumns l4 move4_2) 12 16 := Span.check (by decide +kernel)
private theorem c4_2_16 : Span (matchColumns l4 move4_2) 16 20 := Span.check (by decide +kernel)
private theorem c4_2_20 : Span (matchColumns l4 move4_2) 20 24 := Span.check (by decide +kernel)

private theorem columns4_2 : Span (matchColumns l4 move4_2) 0 24 :=
  (Span.join
    (Span.join
    c4_2_0
    (Span.join
    c4_2_4
    c4_2_8))
    (Span.join
    c4_2_12
    (Span.join
    c4_2_16
    c4_2_20)))

private theorem r4_2_0 : Span (matchRows l4 move4_2) 0 64 := Span.check (by decide +kernel)

private theorem rows4_2 : Span (matchRows l4 move4_2) 0 64 :=
  r4_2_0

theorem cov4_2 : Covariant l4 move4_2 :=
  transport (fun j hj => columns4_2 j (Nat.zero_le _) hj)
    (fun r hr => rows4_2 r (Nat.zero_le _) hr)

private theorem c4_3_0 : Span (matchColumns l4 move4_3) 0 4 := Span.check (by decide +kernel)
private theorem c4_3_4 : Span (matchColumns l4 move4_3) 4 8 := Span.check (by decide +kernel)
private theorem c4_3_8 : Span (matchColumns l4 move4_3) 8 12 := Span.check (by decide +kernel)
private theorem c4_3_12 : Span (matchColumns l4 move4_3) 12 16 := Span.check (by decide +kernel)
private theorem c4_3_16 : Span (matchColumns l4 move4_3) 16 20 := Span.check (by decide +kernel)
private theorem c4_3_20 : Span (matchColumns l4 move4_3) 20 24 := Span.check (by decide +kernel)

private theorem columns4_3 : Span (matchColumns l4 move4_3) 0 24 :=
  (Span.join
    (Span.join
    c4_3_0
    (Span.join
    c4_3_4
    c4_3_8))
    (Span.join
    c4_3_12
    (Span.join
    c4_3_16
    c4_3_20)))

private theorem r4_3_0 : Span (matchRows l4 move4_3) 0 64 := Span.check (by decide +kernel)

private theorem rows4_3 : Span (matchRows l4 move4_3) 0 64 :=
  r4_3_0

theorem cov4_3 : Covariant l4 move4_3 :=
  transport (fun j hj => columns4_3 j (Nat.zero_le _) hj)
    (fun r hr => rows4_3 r (Nat.zero_le _) hr)

private theorem c4_4_0 : Span (matchColumns l4 move4_4) 0 4 := Span.check (by decide +kernel)
private theorem c4_4_4 : Span (matchColumns l4 move4_4) 4 8 := Span.check (by decide +kernel)
private theorem c4_4_8 : Span (matchColumns l4 move4_4) 8 12 := Span.check (by decide +kernel)
private theorem c4_4_12 : Span (matchColumns l4 move4_4) 12 16 := Span.check (by decide +kernel)
private theorem c4_4_16 : Span (matchColumns l4 move4_4) 16 20 := Span.check (by decide +kernel)
private theorem c4_4_20 : Span (matchColumns l4 move4_4) 20 24 := Span.check (by decide +kernel)

private theorem columns4_4 : Span (matchColumns l4 move4_4) 0 24 :=
  (Span.join
    (Span.join
    c4_4_0
    (Span.join
    c4_4_4
    c4_4_8))
    (Span.join
    c4_4_12
    (Span.join
    c4_4_16
    c4_4_20)))

private theorem r4_4_0 : Span (matchRows l4 move4_4) 0 64 := Span.check (by decide +kernel)

private theorem rows4_4 : Span (matchRows l4 move4_4) 0 64 :=
  r4_4_0

theorem cov4_4 : Covariant l4 move4_4 :=
  transport (fun j hj => columns4_4 j (Nat.zero_le _) hj)
    (fun r hr => rows4_4 r (Nat.zero_le _) hr)

private theorem c4_5_0 : Span (matchColumns l4 move4_5) 0 4 := Span.check (by decide +kernel)
private theorem c4_5_4 : Span (matchColumns l4 move4_5) 4 8 := Span.check (by decide +kernel)
private theorem c4_5_8 : Span (matchColumns l4 move4_5) 8 12 := Span.check (by decide +kernel)
private theorem c4_5_12 : Span (matchColumns l4 move4_5) 12 16 := Span.check (by decide +kernel)
private theorem c4_5_16 : Span (matchColumns l4 move4_5) 16 20 := Span.check (by decide +kernel)
private theorem c4_5_20 : Span (matchColumns l4 move4_5) 20 24 := Span.check (by decide +kernel)

private theorem columns4_5 : Span (matchColumns l4 move4_5) 0 24 :=
  (Span.join
    (Span.join
    c4_5_0
    (Span.join
    c4_5_4
    c4_5_8))
    (Span.join
    c4_5_12
    (Span.join
    c4_5_16
    c4_5_20)))

private theorem r4_5_0 : Span (matchRows l4 move4_5) 0 64 := Span.check (by decide +kernel)

private theorem rows4_5 : Span (matchRows l4 move4_5) 0 64 :=
  r4_5_0

theorem cov4_5 : Covariant l4 move4_5 :=
  transport (fun j hj => columns4_5 j (Nat.zero_le _) hj)
    (fun r hr => rows4_5 r (Nat.zero_le _) hr)

end RamseySeven.Lookup
