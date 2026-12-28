import RamseySeven.Marked.Contexts.Book

/-! # Ten ordered positions with a distinguished seven-clique

Only off-diagonal entries are read, even if sampled labels coincide.
The positions of the distinguished clique may change under an isomorphism.
-/

noncomputable section
open scoped Classical
namespace RamseySeven.Mark
open Comparison Comparison.Catalogue Comparison.Flags Comparison.Sampling Sum

abbrev Outer := Fin 3
abbrev Ten := Member ⊕ Outer

def encode (x y z : Bool) : Triple :=
  ⟨((if x then 1 else 0) + (if y then 2 else 0) + (if z then 4 else 0)),
    by cases x <;> cases y <;> cases z <;> decide⟩

def readBit (x : Triple) (j : Outer) : Bool := x.val.testBit j.val

@[simp] theorem encode_readBit (t : Triple) :
    encode (readBit t 0) (readBit t 1) (readBit t 2) = t := by
  revert t
  decide +kernel

@[simp] theorem readBit_encode (f : Outer → Bool) (i : Outer) :
    readBit (encode (f 0) (f 1) (f 2)) i = f i := by
  have h (x y z : Bool) :
      readBit (encode x y z) 0 = x ∧ readBit (encode x y z) 1 = y ∧
      readBit (encode x y z) 2 = z := by revert x y z; decide +kernel
  obtain ⟨u,v,w⟩ := h (f 0) (f 1) (f 2)
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide with rfl | rfl | rfl
  · exact u
  · exact v
  · exact w

def outerEdge (e : Triple) (i j : Outer) := e.val.testBit (i.val + j.val - 1)

@[simp] theorem outer_recover (e : Triple) :
    encode (outerEdge e 0 1) (outerEdge e 0 2) (outerEdge e 1 2) = e := by
  revert e
  decide +kernel

def scene (r : Pattern) (e : Triple) : Graph Ten
  | inl _, inl _ => true
  | inl i, inr j | inr j, inl i => readBit (r i) j
  | inr i, inr j => outerEdge e i j

def hits (a : Graph Ten) (i : Member) : Triple :=
  encode (a (inl i) (inr 0)) (a (inl i) (inr 1)) (a (inl i) (inr 2))

def links (a : Graph Ten) : Triple :=
  encode (a (inr 0) (inr 1)) (a (inr 0) (inr 2)) (a (inr 1) (inr 2))

def agrees (a : Graph Ten) (r : Pattern) (e : Triple) :=
  ∀ i j, i ≠ j → a i j = scene r e i j

theorem agrees_iff {a : Graph Ten} (ha : Symmetric a) (r : Pattern) (e : Triple) :
    agrees a r e ↔ full a (inl : Member → Ten) ∧ hits a = r ∧ links a = e := by
  constructor
  · intro h
    refine ⟨fun i j hij => h _ _ (fun H => hij (inl.inj H)),?_,?_⟩
    · funext i
      unfold hits
      rw [h _ _ (by simp),h _ _ (by simp),h _ _ (by simp)]
      exact encode_readBit _
    · unfold links
      rw [h _ _ (by simp),h _ _ (by simp),h _ _ (by simp)]
      exact outer_recover _
  · rintro ⟨q,rfl,rfl⟩ (i|i) (j|j) hij
    · exact q _ _ (fun h => hij (congrArg inl h))
    · exact (readBit_encode (fun k => a (inl i) (inr k)) j).symm
    · rw [ha]
      exact (readBit_encode (fun k => a (inl j) (inr k)) i).symm
    · have ne : i ≠ j := fun h => hij (congrArg inr h)
      change a (inr i) (inr j) = outerEdge (links a) i j
      have ht (x y z : Bool) :
          readBit (encode x y z) 0 = x ∧ readBit (encode x y z) 1 = y ∧
          readBit (encode x y z) 2 = z := by revert x y z; decide +kernel
      obtain ⟨u,v,w⟩ := ht (a (inr 0) (inr 1)) (a (inr 0) (inr 2)) (a (inr 1) (inr 2))
      have tri : ∀ i : Outer, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases tri i with rfl | rfl | rfl <;> rcases tri j with rfl | rfl | rfl <;>
        first
        | exact (ne rfl).elim
        | exact u.symm
        | exact v.symm
        | exact w.symm
        | exact (ha _ _).trans u.symm
        | exact (ha _ _).trans v.symm
        | exact (ha _ _).trans w.symm

variable {α : Type} [Fintype α] (p : α → ℝ) (b : Graph α)

def probability (r : Pattern) (e : Triple) :=
  draw p fun v => yes (agrees (pull b v) r e)

theorem prob_nonneg (hp : Law p) (r : Pattern) (e : Triple) :
    0 ≤ probability p b r e :=
  draw_nonneg hp _ fun _ => by unfold yes; split <;> norm_num

theorem prob_iso {r s : Pattern} {e f : Triple} (π : Equiv.Perm Ten)
    (same : ∀ i j, i ≠ j → scene r e i j = scene s f (π i) (π j)) :
    probability p b r e = probability p b s f := by
  unfold probability
  rw [← reindex p π]
  congr 1
  funext v
  apply congrArg yes
  apply propext
  constructor
  · intro h i j hij
    obtain ⟨x,rfl⟩ := π.surjective i
    obtain ⟨y,rfl⟩ := π.surjective j
    have ne := fun he => hij (congrArg π he)
    exact (h x y ne).trans (same x y ne)
  · intro h i j hij
    exact (h _ _ (π.injective.ne hij)).trans (same i j hij).symm

theorem prob_perm (r : Pattern) (e : Triple) (σ : Equiv.Perm Member) :
    probability p b (r ∘ σ) e = probability p b r e := by
  apply prob_iso p b (Equiv.sumCongr σ (Equiv.refl _))
  rintro (i|i) (j|j) _ <;> rfl

def observed (U : Pattern → Triple → ℝ) :=
  draw p fun v : Ten → α =>
    yes (full b (v ∘ inl : Member → α)) * U (hits (pull b v)) (links (pull b v))

theorem census (hb : Symmetric b) (U : Pattern → Triple → ℝ)
    (invU : ∀ r e (σ : Equiv.Perm Member), U (r ∘ σ) e = U r e) :
    observed p b U = ∑ i, ∑ e, (copies (representative book i) : ℝ) *
      (probability p b (representative book i) e * U (representative book i) e) := by
  let F := fun r => ∑ e, probability p b r e * U r e
  have eq : observed p b U = ∑ r, F r := by
    unfold observed F probability draw
    simp only [Finset.sum_mul]
    conv_rhs => enter [2,r]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv : Symmetric (pull b v) := fun i j => hb _ _
    have hf : full (pull b v) (inl : Member → Ten) = full b (v ∘ inl : Member → α) := rfl
    simp only [yes,agrees_iff hv,hf,ite_and,mul_ite,ite_mul,mul_zero,zero_mul]
    by_cases h : full b (v ∘ inl : Member → α) <;> simp [h,mul_assoc]
  rw [eq,pattern_cover F (by intro r σ; simp only [F,prob_perm,invU])]
  simp only [F,Finset.mul_sum]

end RamseySeven.Mark
