-- Modified from jamesal1/ramsey_proofs
-- at 1f1bdfb46169602c71b3578d67855ac70e975eb0 (Apache-2.0). See NOTICE.
-- c89d/lean/Orbit.lean
module
public import RamseySeven.OrderEight.Coverage.Cover

/-! # Relabelling-invariant finite checks

Adjacent swaps suffice for relabelling. Diagonal erasure follows the convention
in jamesal1's Orbit.lean (Apache-2.0, see NOTICE).
-/

@[expose] public noncomputable section
namespace Comparison.Cover
open Flags
open scoped Classical

variable {n : ℕ} {β : Type}

def erase (a : G n) : G n := fun i j => if i = j then false else a i j

theorem erased {a : G n} (ha : Catalogue.Symmetric a) : Simple (erase a) := by
  constructor
  · intro i j; by_cases e : i = j
    · rw [e]
    simp [erase,e,Ne.symm e,ha i j]
  · intro i; simp [erase]

/-- Adjacent transpositions generate every relabelling. -/
def Adjacent (f : G (n+1) → β) : Prop :=
  ∀ (i : Fin n) (a : G (n+1)), Simple a →
    f (pull a (Equiv.swap i.castSucc i.succ)) = f a

theorem Adjacent.invariant {f : G (n+1) → β} (h : Adjacent f)
    (σ : Equiv.Perm (Fin (n+1))) (a : G (n+1)) (ha : Simple a) :
    f (pull a σ) = f a := by
  have mem : σ ∈ Submonoid.closure (Set.range fun i : Fin n =>
      Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  induction mem using Submonoid.closure_induction generalizing a with
  | mem τ ht =>
    obtain ⟨i,rfl⟩ := ht
    exact h i a ha
  | one => rfl
  | mul x y _ _ hx hy =>
    exact (hy (pull a x) ⟨fun _ _ => ha.1 _ _, fun _ => ha.2 _⟩).trans (hx a ha)

/-- Transfer an invariant predicate from the deck to all labelled simple graphs. -/
theorem all_of_deck {r : Deck} (h : Covers (n+1) r) {P : G (n+1) → Prop}
    (inv : Adjacent P) (ok : ∀ i < r.size, P (graph (n+1) (r.atIndex i)))
    (a : G (n+1)) (ha : Simple a) : P a := by
  obtain ⟨i,hi,σ,e⟩ := h a ha
  rw [e, inv.invariant σ _ (simple _ _)]
  exact ok i hi

end Comparison.Cover
