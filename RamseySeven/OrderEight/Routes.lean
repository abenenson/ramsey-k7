import RamseySeven.OrderEight.Objective

/-! # Routes for the 56, 28 and 8 subsets -/

noncomputable section
namespace RamseySeven.Lookup
open Comparison.Cover
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

def obj5 : Objective :=
  ⟨sampleOf 5 3 rfl, sets5, 0x8d11f58d1e358d72358fa2359da235f1a2358d1f858d73858fa3859da385f1a3858d7c458fac459dac45f1ac458fe4459de445f1e4459f3445f33445fa34458d1fa88d73a88fa3a89da3a8f1a3a88d7c688fac689dac68f1ac688fe4689de468f1e4689f3468f33468fa34688d7d488fad489dad48f1ad488fe5489de548f1e5489f3548f33548fa35488fea889dea88f1ea889f3a88f33a88fa3a889f5688f35688fa5688fac688, 0xdf6d74cb3c70bedbacae9aa89a79258e286079f75c69b6576155944d24113cd38b30a247205184083040df6d73d32c70bafb6caaba67a2696392285f81e75b71a6195d65154d149038f34c28b2091c61050c1080df6d35cf2c6fc2eb6bb2aa689649e68e28217de71d6da6565585d44934503cc2ce34a2461481c40c2001df5db4cf2c31beeb6ca279abaa99648e18a07de75961771b6965544cf38d49140c2ca2481c3081185100db7d74cf2c6caeaa70beeb689e69648e275c6da8607de6585d65544d24502481c61443ce34c2ca0c2040df1c2fbaddb5d33cacaeaa689e69648e28607de4d24503ce34c2ca75c6da6585d65542481c61440c2040df6d74cf28a181f79d71b699617595531c2fbadb2baa9a279a59234d24503ce34c2ca2481c61440c2040⟩

theorem ready5 : Ready obj5 := by
  have sets : every (inspectSet obj5) 56 = true := by decide +kernel
  have switches : ∀ k : Fin 7, every (inspectSwap obj5 k) 56 = true := by decide +kernel
  exact ⟨fun _ hi => every_spec sets hi, fun k _ hi => every_spec (switches k) hi⟩

def obj6 : Objective :=
  ⟨sampleOf 6 2 rfl, sets6, 0xb1a23eb1a3c6b1ae46b1f446b3b446be3446f63446b1a3f0b1ae70b1f470b3b470be3470f63470b1af88b1f588b3b588be3588f63588b1fc88b3bc88be3c88f63c88b3e688be6688f66688bf4688f74688fac688, 0x6da6585d55944d244f40e34c28b2481871431010806da6585975544d24113ce34b30a2472061050c20016da6576165544d14903ce30d2ca2091c61420440c06da6195d65544934503cd38c2ca2451032071820406d96985d65535124503ce2481c634c2ca1440c204069b6585d655438d30b29349140f2481c61440c20406d44d24503da6585d654e34c2ca2481c61440c2040⟩

theorem ready6 : Ready obj6 := by
  have sets : every (inspectSet obj6) 28 = true := by decide +kernel
  have switches : ∀ k : Fin 7, every (inspectSwap obj6 k) 28 = true := by decide +kernel
  exact ⟨fun _ hi => every_spec sets hi, fun k _ hi => every_spec (switches k) hi⟩

def obj7 : Objective :=
  ⟨sampleOf 7 1 rfl, sets7, 0xd63447d63478d635c8d63e88d67688d7c688dec688fac688, 0x1c61440c20011c61440c10801c61440830401c61431020401c61050c20401c51840c20401871440c2040⟩

theorem ready7 : Ready obj7 := by
  have sets : every (inspectSet obj7) 8 = true := by decide +kernel
  have switches : ∀ k : Fin 7, every (inspectSwap obj7 k) 8 = true := by decide +kernel
  exact ⟨fun _ hi => every_spec sets hi, fun k _ hi => every_spec (switches k) hi⟩

end RamseySeven.Lookup
