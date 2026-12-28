import RamseySeven.Marked.Scoring

/-! # Counting an entire marked isomorphism class

An ordered choice of outsiders determines the context, because the seven
remaining responses determine a signature and the three edges determine
the low bits. Only off-diagonal edges enter the argument.
-/

noncomputable section
namespace RamseySeven.Mark.Obstruction
open Comparison.Cover Sum Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

abbrev graph (i : Context) := scene (family i) (outside i)

/-- Any transfer of the ten positions preserving the colours on distinct pairs. -/
def Same (i j : Context) :=
  ∃ π : Equiv.Perm Ten, ∀ a b, a ≠ b → graph i a b = graph j (π a) (π b)

theorem Same.trans {i j k} (a : Same i j) (b : Same j k) : Same i k := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,g⟩ := b
  exact ⟨p.trans q,fun x y n => (h x y n).trans (g _ _ (p.injective.ne n))⟩

theorem Same.symm {i j} (a : Same i j) : Same j i := by
  obtain ⟨p,h⟩ := a
  refine ⟨p.symm,fun x y n => ?_⟩
  simpa using (h _ _ (p.symm.injective.ne n)).symm

private theorem separated : Function.Injective (signature ∘ representative book) := by
  have valid : Span (checkEntry book) 0 3432 := Span.check (by decide +kernel)
  exact (complete_book (by decide +kernel) (by decide +kernel) valid).1

private def stamp (k : Context) (x y z v : Ten) :=
  if v = x ∨ v = y ∨ v = z then 0 else
    8 ^ (encode (graph k v x) (graph k v y) (graph k v z)).val

private def edgeBits (k : Context) (x y z : Ten) :=
  encode (graph k x y) (graph k x z) (graph k y z)

private theorem recover {i k : Context} (π : Equiv.Perm Ten)
    (h : ∀ a b, a ≠ b → graph i a b = graph k (π a) (π b)) :
    (∑ v, stamp k (π (inr 0)) (π (inr 1)) (π (inr 2)) v) = signature (family i) ∧
    edgeBits k (π (inr 0)) (π (inr 1)) (π (inr 2)) = outside i := by
  constructor
  · rw [← Equiv.sum_comp π,Fintype.sum_sum_type]
    have zero (j : Outer) : stamp k (π (inr 0)) (π (inr 1)) (π (inr 2)) (π (inr j)) = 0 := by
      rcases show j = 0 ∨ j = 1 ∨ j = 2 by revert j; decide with rfl|rfl|rfl <;> simp [stamp]
    simp only [zero,sum_const_zero,add_zero]
    refine sum_congr rfl fun j _ => ?_
    simp only [stamp,Equiv.apply_eq_iff_eq,Sum.inl_ne_inr,
      or_self,ite_false,← h (inl j) (inr 0) (by simp),← h (inl j) (inr 1) (by simp),
      ← h (inl j) (inr 2) (by simp)]
    simp only [graph,scene,encode_readBit]
  unfold edgeBits
  rw [← h _ _ (by simp),← h _ _ (by simp),← h _ _ (by simp)]
  exact outer_recover _

abbrev Address := Fin 10 × Fin 10 × Fin 10

private def addr (p : Equiv.Perm Ten) : Address :=
  (labels (p (inr 0)), labels (p (inr 1)), labels (p (inr 2)))

private theorem unique {i j k : Context} (p q : Equiv.Perm Ten)
    (hp : ∀ a b, a ≠ b → graph i a b = graph k (p a) (p b))
    (hq : ∀ a b, a ≠ b → graph j a b = graph k (q a) (q b))
    (e : addr p = addr q) : i = j := by
  simp only [addr,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at e
  have u := recover p hp
  rw [e.1,e.2.1,e.2.2] at u
  have v := recover q hq
  apply positions.symm.injective
  exact Prod.ext (separated (u.1.symm.trans v.1)) (u.2.symm.trans v.2)

/-- Every absent edge must meet the ordered triple of outsiders. -/
def covers (k : Context) (x y z : Fin 10) : Prop :=
  ∀ a b : Fin 10, a ≠ b → a ≠ x → a ≠ y → a ≠ z → b ≠ x → b ≠ y → b ≠ z →
    atEdge k a b = true

instance (k : Context) (x y z : Fin 10) : Decidable (covers k x y z) := by
  unfold covers
  infer_instance

private theorem covered {i k : Context} (p : Equiv.Perm Ten)
    (hp : ∀ a b, a ≠ b → graph i a b = graph k (p a) (p b)) :
    covers k (addr p).1 (addr p).2.1 (addr p).2.2 := by
  intro a b ne ax ay az bx by' bz
  obtain ⟨x,rfl⟩ := (p.trans labels).surjective a
  obtain ⟨y,rfl⟩ := (p.trans labels).surjective b
  change atEdge k (labels (p x)) (labels (p y)) = true
  rw [atEdge_eq]
  have n : x ≠ y := fun e => ne (congrArg (p.trans labels) e)
  change graph k _ _ = _
  rw [← hp x y n]
  have member (v : Ten) (l : p.trans labels v ≠ (addr p).1)
      (m : p.trans labels v ≠ (addr p).2.1) (r : p.trans labels v ≠ (addr p).2.2) :
      ∃ u : Member, v = inl u := by
    rcases v with u|j
    · exact ⟨u,rfl⟩
    rcases (show ∀ j : Outer, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl|rfl|rfl
    · exact (l rfl).elim
    · exact (m rfl).elim
    exact (r rfl).elim
  obtain ⟨v,rfl⟩ := member x ax ay az
  obtain ⟨w,rfl⟩ := member y bx by' bz
  rfl

/-- An exhaustive address test and one isomorphism per entry suffice. -/
theorem classify (k : Context) (S : Finset Context) (A : Finset Address)
    (size : A.card ≤ S.card)
    (complete : ∀ x y z, covers k x y z → (x,y,z) ∈ A)
    (inside : ∀ i ∈ S, Same i k) : ∀ i, i ∈ S ↔ Same i k := by
  classical
  let T := univ.filter fun i => Same i k
  have iffT (i) : i ∈ T ↔ Same i k := by simp [T]
  have h (i : Context) : ∃ p : Equiv.Perm Ten,
      i ∈ T → ∀ a b, a ≠ b → graph i a b = graph k (p a) (p b) := by
    by_cases hi : i ∈ T
    · obtain ⟨p,hp⟩ := (iffT i).mp hi
      exact ⟨p,fun _ => hp⟩
    exact ⟨Equiv.refl _,fun e => (hi e).elim⟩
  choose p hp using h
  have bound : T.card ≤ A.card := by
    apply card_le_card_of_injOn (fun i => addr (p i))
    · exact fun i hi => complete _ _ _ (covered (p i) (hp i hi))
    exact fun i hi j hj e => unique (p i) (p j) (hp i hi) (hp j hj) e
  have eq := eq_of_subset_of_card_le
    (show S ⊆ T from fun i hi => (iffT i).mpr (inside i hi)) (bound.trans size)
  rw [eq]
  exact iffT

end RamseySeven.Mark.Obstruction
