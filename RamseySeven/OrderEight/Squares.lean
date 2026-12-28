import RamseySeven.OrderEight.Independent
import RamseySeven.OrderEight.Lookup.Geometry

/-! # The 518 splits give an expected sum of squares -/

noncomputable section
namespace RamseySeven.Lookup
open Comparison Cover Flags
open scoped Classical
set_option maxHeartbeats 50000000
set_option maxRecDepth 16384
set_option Elab.async false

private def indices2 := 0x68d83e88d63ea8c63e8cd43eacc43eb0b43e8d523ead423eb1323eb1a23e68e83d88e63dc8c63d8ce43dccc43dd0b43d8d623dcd423dd1323dd1a23d68f83588f635e8c6358cf435ecc435f0b4358d7235ed4235f13235f1a23568ea3ca8e63cc8d63cace43cccd43cd4b43cad623ccd523cd5323cd5a23c68fa34a8f634e8d634acf434ecd434f4b434ad7234ed5234f53234f5a23468fc2cc8f62ce8e62cccf42cece42cf8b42ccd722ced622cf9322cf9a22c88ea3ba8e83bc8d83bb0e43bd0d43bd4c43bb1623bd1523bd5423bd6223b88fa33a8f833e8d833b0f433f0d433f4c433b17233f15233f54233f6223388fc2bc8f82be8e82bd0f42bf0e42bf8c42bd1722bf1622bf9422bfa222ba8fc23c8fa23e8ea23d4f423f4e423f8d423d57223f56223f95223faa2238cea3aace83accd83ab0e63ad0d63ad4c63ab1e23ad1d23ad5c23ad6323a8cfa32acf832ecd832b0f632f0d632f4c632b1f232f1d232f5c232f632328cfc2accf82aece82ad0f62af0e62af8c62ad1f22af1e22af9c22afa322aacfc22ccfa22ecea22d4f622f4e622f8d622d5f222f5e222f9d222fab222b0fc1ad0fa1af0ea1ad4f81af4e81af8d81ad6721af6621afa521afac21a8d6a39ad6839cd5839b16639d15639d54639b1e439d1d439d5c439d634398d7a31ad7831ed5831b17631f15631f54631b1f431f1d431f5c431f634318d7c29cd7829ed6829d17629f16629f94629d1f429f1e429f9c429fa3429ad7c21cd7a21ed6a21d57621f56621f95621d5f421f5e421f9d421fab421b17c19d17a19f16a19d57819f56819f95819d67419f66419fa5419fac419b1fc11d1fa11f1ea11d5f811f5e811f9d811d67611f66611fa5611fac6118d6a78ad6878cd5878b16678d15678d54678b1e478d1d478d5c478d634788d7a70ad7870ed5870b17670f15670f54670b1f470f1d470f5c470f634708d7c68cd7868ed6868d17668f16668f94668d1f468f1e468f9c468fa3468ad7c60cd7a60ed6a60d57660f56660f95660d5f460f5e460f9d460fab460b17c58d17a58f16a58d57858f56858f95858d67458f66458fa5458fac458b1fc50d1fa50f1ea50d5f850f5e850f9d850d67650f66650fa5650fac650b1fc88d1fa88f1ea88d5f888f5e888f9d888d67688f66688fa5688fac688
private def form2 := regular 2 3 (by decide)
private theorem f2_0 : Span (ShapeCheck scheme.two form2 indices2) 0 32 := Span.check (by decide +kernel)
private theorem f2_32 : Span (ShapeCheck scheme.two form2 indices2) 32 64 := Span.check (by decide +kernel)
private theorem f2_64 : Span (ShapeCheck scheme.two form2 indices2) 64 96 := Span.check (by decide +kernel)
private theorem f2_96 : Span (ShapeCheck scheme.two form2 indices2) 96 128 := Span.check (by decide +kernel)
private theorem f2_128 : Span (ShapeCheck scheme.two form2 indices2) 128 160 := Span.check (by decide +kernel)
private theorem f2_160 : Span (ShapeCheck scheme.two form2 indices2) 160 192 := Span.check (by decide +kernel)
private theorem f2_192 : Span (ShapeCheck scheme.two form2 indices2) 192 224 := Span.check (by decide +kernel)
private theorem f2_224 : Span (ShapeCheck scheme.two form2 indices2) 224 256 := Span.check (by decide +kernel)
private theorem f2_256 : Span (ShapeCheck scheme.two form2 indices2) 256 280 := Span.check (by decide +kernel)

private theorem arranged2 : Span (ShapeCheck scheme.two form2 indices2) 0 280 :=
  (Span.join
    (Span.join
    (Span.join
    f2_0
    f2_32)
    (Span.join
    f2_64
    f2_96))
    (Span.join
    (Span.join
    f2_128
    f2_160)
    (Span.join
    f2_192
    (Span.join
    f2_224
    f2_256))))


private def indices4 := 0x458fac650fac688fac460fab850fab888fab468fa3a50fa3a88fa3470f63c50f63c88f63478d63e50d63e88d63660faa858faa8c8faa668fa2a58fa2ac8fa2670f62c58f62cc8f62678d62e58d62ec8d62868f9aa60f9ab08f9a870f5ac60f5ad08f5a878d5ae60d5af08d5aa70f1ac68f1ad48f1aa78d1ae68d1af48d1ac78b1ae70b1af88b1a6a0fa9898fa98d0fa96a8fa1a98fa1ad0fa16b0f61c98f61cd0f616b8d61e98d61ed0d618a8f99aa0f99b10f998b0f59ca0f59d10f598b8d59ea0d59f10d59ab0f19ca8f19d50f19ab8d19ea8d19f50d19cb8b19eb0b19f90b198e8f91ae0f91b18f918f0f51ce0f51d18f518f8d51ee0d51f18d51af0f11ce8f11d58f11af8d11ee8d11f58d11cf8b11ef0b11f98b11b30ed1d28ed1d60ed1b38cd1f28cd1f60cd1d38ad1f30ad1fa0ad1d788d1f708d1fa88d16a1fa8899fa88d1fa86a9fa0a99fa0ad1fa06b1f60c99f60cd1f606b9d60e99d60ed1d608a9f98aa1f98b11f988b1f58ca1f58d11f588b9d58ea1d58f11d58ab1f18ca9f18d51f18ab9d18ea9d18f51d18cb9b18eb1b18f91b188e9f90ae1f90b19f908f1f50ce1f50d19f508f9d50ee1d50f19d50af1f10ce9f10d59f10af9d10ee9d10f59d10cf9b10ef1b10f99b10b31ed0d29ed0d61ed0b39cd0f29cd0f61cd0d39ad0f31ad0fa1ad0d798d0f718d0fa98d08eaf88ae2f88b1af888f2f48ce2f48d1af488fad48ee2d48f1ad48af2f08ceaf08d5af08afad08eead08f5ad08cfab08ef2b08f9ab08b32ec8d2aec8d62ec8b3acc8f2acc8f62cc8d3aac8f32ac8fa2ac8d7a8c8f728c8faa8c8b33e88d2be88d63e88b3bc88f2bc88f63c88d3ba88f33a88fa3a88d7b888f73888fab888d7c688f74688fac688
private def form4 := regular 4 2 (by decide)
private theorem f4_0 : Span (ShapeCheck scheme.four form4 indices4) 0 32 := Span.check (by decide +kernel)
private theorem f4_32 : Span (ShapeCheck scheme.four form4 indices4) 32 64 := Span.check (by decide +kernel)
private theorem f4_64 : Span (ShapeCheck scheme.four form4 indices4) 64 96 := Span.check (by decide +kernel)
private theorem f4_96 : Span (ShapeCheck scheme.four form4 indices4) 96 128 := Span.check (by decide +kernel)
private theorem f4_128 : Span (ShapeCheck scheme.four form4 indices4) 128 160 := Span.check (by decide +kernel)
private theorem f4_160 : Span (ShapeCheck scheme.four form4 indices4) 160 192 := Span.check (by decide +kernel)
private theorem f4_192 : Span (ShapeCheck scheme.four form4 indices4) 192 210 := Span.check (by decide +kernel)

private theorem arranged4 : Span (ShapeCheck scheme.four form4 indices4) 0 210 :=
  (Span.join
    (Span.join
    f4_0
    (Span.join
    f4_32
    f4_64))
    (Span.join
    (Span.join
    f4_96
    f4_128)
    (Span.join
    f4_160
    f4_192)))


private def indices6 := 0x23eb1a43eb1963eb1183ead1a3e8d1c3d8d1e358d147eb1867eb1087ead0a7e8d0c7d8d0e758d06beb088beac8abe8c8cbd8c8eb58c88fea88afe888cfd888ef5888b3e688d3d688f35688d7c688f74688fac688
private def form6 := regular 6 1 (by decide)
private theorem f6_0 : Span (ShapeCheck scheme.six form6 indices6) 0 28 := Span.check (by decide +kernel)

private theorem arranged6 : Span (ShapeCheck scheme.six form6 indices6) 0 28 :=
  f6_0


theorem weight_nonneg {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}
    (hp : Law p) (hb : Catalogue.Symmetric b) (fs : Family) (c : Channel) :
    0 ≤ draw p (fun v => (weight fs c scheme (code (pull b v)) : ℝ)) := by
  simp only [weight, Int.cast_add, Int.cast_mul, Int.cast_ofNat, draw_add, draw_mul]
  refine add_nonneg (mul_nonneg (by norm_num) ?_)
    (add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_))
  · exact subtotal_nonneg hp hb (fun i hi => arranged2 i (Nat.zero_le _) hi) fs c
  · exact subtotal_nonneg hp hb (fun i hi => arranged4 i (Nat.zero_le _) hi) fs c
  · exact subtotal_nonneg hp hb (fun i hi => arranged6 i (Nat.zero_le _) hi) fs c

end RamseySeven.Lookup
