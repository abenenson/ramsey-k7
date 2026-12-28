import RamseySeven.Limitations.ClassCount
import RamseySeven.FivePrice.Ticket
import RamseySeven.TwoPrice.Ticket

/-! # Fixed-weight obstruction to removing the two within-class overlap families

The two marked graphs have the same twelve possible outsider addresses.
For each ticket the complete class has positive total score before deletion
and negative total afterwards. No alternative potential or rearrangement of
the isomorphisms can then satisfy all the inequalities.
-/

noncomputable section
namespace RamseySeven.Mark.Obstruction
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option Elab.async false
set_option synthInstance.maxSize 4096

/-- Delete precisely the two families indexed from 18 onward. -/
def omitParts (t : Ticket) : Ticket :=
  { t with factors := fun j => if 18 ≤ j then [] else t.factors j }

/-- The inequalities with arbitrary real potentials in raw score units. -/
def Repair (t : Ticket) (π : Equiv.Perm Context) (A : Context → ℝ) :=
  ∀ i, A (π i) - A i ≤ result (omitParts t) i

private theorem impossible {S : Finset Context} {k : Context} {t : Ticket}
    (full : ∀ i, i ∈ S ↔ Same i k)
    (neg : ∑ i ∈ S, result (omitParts t) i < 0)
    (π : Equiv.Perm Context) (ok : ∀ i, Same i (π i)) (A : Context → ℝ) :
    ¬ Repair t π A := by
  intro h
  have perm (i) : i ∈ S ↔ π i ∈ S := by
    rw [full,full]
    exact ⟨(ok i).symm.trans,(ok i).trans⟩
  have e : ∑ i ∈ S, A (π i) = ∑ i ∈ S, A i :=
    sum_equiv π perm fun _ _ => rfl
  have b := sum_le_sum (s := S) (fun i _ => h i)
  rw [sum_sub_distrib,e,sub_self,← Int.cast_sum] at b
  exact neg.not_ge (by exact_mod_cast b)

private def addresses : Finset Address :=
  {(7,9,6),(7,6,9),(9,7,6),(9,6,7),
   (6,7,9),(6,9,7),(7,9,8),(7,8,9),
   (9,7,8),(9,8,7),(8,7,9),(8,9,7)}

private def meets (x y z a : Fin 10) := a = x ∨ a = y ∨ a = z

private theorem exhaustive {k : Context}
    (missing : ∀ a : Fin 10, a.val < 4 → atEdge k a 7 = false ∧ atEdge k a 9 = false)
    (other : atEdge k 6 8 = false) :
    ∀ x y z, covers k x y z → (x,y,z) ∈ addresses := by
  intro x y z c
  have meet (a b : Fin 10) (n : a ≠ b) (h : atEdge k a b = false) :
      meets x y z a ∨ meets x y z b := by
    unfold meets
    by_contra! e
    exact Bool.false_ne_true (h.symm.trans
      (c a b n e.1.1 e.1.2.1 e.1.2.2 e.2.1 e.2.2.1 e.2.2.2))
  have must (b : Fin 10) (large : 4 ≤ b.val)
      (h : ∀ a : Fin 10, a.val < 4 → atEdge k a b = false) : meets x y z b := by
    by_contra e
    have m (a : Fin 10) (ha : a.val < 4) :=
      (meet a b (by omega) (h a ha)).resolve_right e
    have a := m 0 (by decide)
    have d := m 1 (by decide)
    have f := m 2 (by decide)
    have g := m 3 (by decide)
    unfold meets at *
    omega
  have h7 := must 7 (by decide) fun a ha => (missing a ha).1
  have h9 := must 9 (by decide) fun a ha => (missing a ha).2
  have h68 := meet 6 8 (by decide) other
  have check : ∀ x y z, meets x y z 7 → meets x y z 9 →
      meets x y z 6 ∨ meets x y z 8 → (x,y,z) ∈ addresses := by
    unfold meets
    decide +kernel
  exact check x y z h7 h9 h68

namespace Short

/-- Complete class of the example with context 1176. -/
def members : Finset Context :=
  {49,50,112,265,268,272,1008,1176,2602,2604,2608,2616}

theorem complete : ∀ i, i ∈ members ↔ Same i 1176 := by
  refine classify _ _ addresses (by decide +kernel)
    (exhaustive (by decide +kernel) (by decide +kernel)) ?_
  intro i hi
  simp only [members,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact isoTest_spec (w := 559838186264592384000) (by decide +kernel)
  · exact isoTest_spec (w := 698188766817414021120) (by decide +kernel)
  · exact isoTest_spec (w := 560433862365570662400) (by decide +kernel)
  · exact isoTest_spec (w := 546867819337765355520) (by decide +kernel)
  · exact isoTest_spec (w := 693865311175138344960) (by decide +kernel)
  · exact isoTest_spec (w := 556091191372472647680) (by decide +kernel)
  · exact isoTest_spec (w := 698784442918392299520) (by decide +kernel)
  · exact isoTest_spec (w := 703107898560667975680) (by decide +kernel)
  · exact isoTest_spec (w := 477692529061354536960) (by decide +kernel)
  · exact isoTest_spec (w := 486339440345905889280) (by decide +kernel)
  · exact isoTest_spec (w := 625266481648883466240) (by decide +kernel)
  · exact isoTest_spec (w := 633913392933434818560) (by decide +kernel)

theorem scores :
    (∑ i ∈ members, result Mark.Short.ticket i) = 295537414788000 ∧
    (∑ i ∈ members, result (omitParts Mark.Short.ticket) i) = -2793761594416800 := by
  decide +kernel

/-- Failure for every admissible permutation and every potential. -/
theorem obstruction (π : Equiv.Perm Context) (ok : ∀ i, Same i (π i))
    (A : Context → ℝ) : ¬ Repair Mark.Short.ticket π A :=
  impossible complete (scores.2.trans_lt (by decide)) π ok A

end Short

namespace Frontier

/-- Complete class of the example with context 1178. -/
def members : Finset Context :=
  {53,54,116,267,270,274,1012,1178,2603,2605,2609,2617}

theorem complete : ∀ i, i ∈ members ↔ Same i 1178 := by
  refine classify _ _ addresses (by decide +kernel)
    (exhaustive (by decide +kernel) (by decide +kernel)) ?_
  intro i hi
  simp only [members,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact isoTest_spec (w := 559838186264592384000) (by decide +kernel)
  · exact isoTest_spec (w := 698188766817414021120) (by decide +kernel)
  · exact isoTest_spec (w := 560433862365570662400) (by decide +kernel)
  · exact isoTest_spec (w := 546867819337765355520) (by decide +kernel)
  · exact isoTest_spec (w := 693865311175138344960) (by decide +kernel)
  · exact isoTest_spec (w := 556091191372472647680) (by decide +kernel)
  · exact isoTest_spec (w := 698784442918392299520) (by decide +kernel)
  · exact isoTest_spec (w := 703107898560667975680) (by decide +kernel)
  · exact isoTest_spec (w := 477692529061354536960) (by decide +kernel)
  · exact isoTest_spec (w := 486339440345905889280) (by decide +kernel)
  · exact isoTest_spec (w := 625266481648883466240) (by decide +kernel)
  · exact isoTest_spec (w := 633913392933434818560) (by decide +kernel)

theorem scores :
    (∑ i ∈ members, result Mark.Frontier.ticket i) = 299621992773600 ∧
    (∑ i ∈ members, result (omitParts Mark.Frontier.ticket) i) = -2710332223822702080 := by
  decide +kernel

/-- Failure for every admissible permutation and every potential. -/
theorem obstruction (π : Equiv.Perm Context) (ok : ∀ i, Same i (π i))
    (A : Context → ℝ) : ¬ Repair Mark.Frontier.ticket π A :=
  impossible complete (scores.2.trans_lt (by decide)) π ok A

end Frontier

end RamseySeven.Mark.Obstruction
