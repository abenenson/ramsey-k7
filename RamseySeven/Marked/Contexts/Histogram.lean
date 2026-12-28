module
public import RamseySeven.Sampling.Flags
public import Mathlib.Data.Fintype.Perm

/-! # Counting ordered hit patterns without a trusted list of orbits

The seven members each have a three-bit response to the three outsiders.
A family of candidate patterns is exhaustive when its signatures separate
the orbits and their certified cardinalities add up to eight to the seventh.
-/

@[expose] public noncomputable section
namespace RamseySeven.Mark
open scoped Classical
open Equiv

abbrev Member := Fin 7
abbrev Triple := Fin 8
abbrev Pattern := Member → Triple

def signature (r : Pattern) := ∑ i, 8 ^ (r i).val
def multiplicity (r : Pattern) (t : Triple) :=
  Fintype.card {i // r i = t}
def symmetries (r : Pattern) := ∏ t, Nat.factorial (multiplicity r t)
def copies (r : Pattern) := 5040 / symmetries r

def orbit (r : Pattern) := Set.range fun σ : Perm Member => r ∘ σ
abbrev Stab (r : Pattern) := {σ : Perm Member // r ∘ σ = r}

theorem signature_comp (r : Pattern) (σ : Perm Member) :
    signature (r ∘ σ) = signature r := Equiv.sum_comp σ fun i => (8 : Nat) ^ (r i).val

private def restrict (r : Pattern) (σ : Stab r) (t : Triple) :
    Perm {i // r i = t} :=
  σ.val.subtypePerm (fun i => by
    have e : r (σ.val i) = r i := congrFun σ.property i
    rw [e])

private def glue (r : Pattern) (f : ∀ t, Perm {i // r i = t}) : Perm Member :=
  (sigmaFiberEquiv r).symm.trans
    ((sigmaCongrRight f).trans (sigmaFiberEquiv r))

private theorem glue_apply (r : Pattern) (f : ∀ t, Perm {i // r i = t})
    (i : Member) : glue r f i = (f (r i) ⟨i,rfl⟩).val := rfl

private theorem stab_card (r : Pattern) : Fintype.card (Stab r) = symmetries r := by
  have bij : Function.Bijective (restrict r) := by
    constructor
    · intro σ τ h
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact congrArg Subtype.val (congrArg (fun p => p ⟨i,rfl⟩) (congrFun h (r i)))
    intro f
    have fixed : r ∘ glue r f = r := funext fun i => (f (r i) ⟨i,rfl⟩).property
    refine ⟨⟨glue r f,fixed⟩,?_⟩
    funext t
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    apply Subtype.ext
    exact glue_apply r f i
  rw [Fintype.card_congr (Equiv.ofBijective _ bij), Fintype.card_pi]
  simp only [Fintype.card_perm, multiplicity, symmetries]

private def witness (r : Pattern) (s : orbit r) : Perm Member := s.property.choose

private theorem realizes (r : Pattern) (s : orbit r) : r ∘ witness r s = s.val :=
  s.property.choose_spec

private def recover (r : Pattern) (x : orbit r × Stab r) :=
  (witness r x.1).trans x.2.val

private theorem recover_spec (r : Pattern) (s : orbit r) (τ : Stab r) :
    r ∘ recover r (s,τ) = s.val := by
  change (r ∘ τ.val) ∘ witness r s = _
  rw [τ.property, realizes]

private theorem recover_bij (r : Pattern) : Function.Bijective (recover r) := by
  constructor
  · rintro ⟨s,σ⟩ ⟨t,τ⟩ eq
    have st : s = t := by
      apply Subtype.ext
      rw [← recover_spec r s σ,eq,recover_spec]
    subst t
    have e : σ = τ := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      obtain ⟨j,rfl⟩ := (witness r s).surjective i
      exact DFunLike.congr_fun eq j
    rw [e]
  intro σ
  let s : orbit r := ⟨r ∘ σ, σ,rfl⟩
  let τ := (witness r s).symm.trans σ
  have ht : r ∘ τ = r := by
    change s.val ∘ (witness r s).symm = r
    rw [← realizes r s]
    funext i
    simp
  refine ⟨(s,⟨τ,ht⟩),?_⟩
  apply Equiv.ext
  intro i
  change σ ((witness r s).symm (witness r s i)) = σ i
  simp

theorem orbit_card (r : Pattern) : Fintype.card (orbit r) = copies r := by
  have e := Fintype.card_congr (Equiv.ofBijective _ (recover_bij r))
  rw [Fintype.card_prod,stab_card,Fintype.card_perm,Fintype.card_fin] at e
  have pos : 0 < symmetries r := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  unfold copies
  rw [show 5040 = Nat.factorial 7 by decide, ← e, Nat.mul_div_cancel _ pos]

variable {ι : Type} [Fintype ι]

theorem sum_patterns (r : ι → Pattern) (sep : Function.Injective (signature ∘ r))
    (total : ∑ i, copies (r i) = 2097152)
    (f : Pattern → ℝ) (invariant : ∀ y (σ : Perm Member), f (y ∘ σ) = f y) :
    ∑ y, f y = ∑ i, (copies (r i) : ℝ) * f (r i) := by
  let project : (Σ i, orbit (r i)) → Pattern := fun v => v.2.val
  have inj : Function.Injective project := by
    rintro ⟨i,s⟩ ⟨j,t⟩ e
    have k : i = j := by
      apply sep
      change signature (r i) = signature (r j)
      rw [← signature_comp _ (witness (r i) s),realizes,
          ← signature_comp (r j) (witness (r j) t),realizes]
      exact congrArg signature e
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext e)
  have eq : Fintype.card (Σ i, orbit (r i)) = Fintype.card Pattern := by
    rw [Fintype.card_sigma]
    simp_rw [orbit_card]
    rw [total,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    decide
  let E := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card project).mpr ⟨inj,eq⟩)
  rw [← E.sum_comp f, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have H (s : orbit (r i)) : f (E ⟨i,s⟩) = f (r i) := by
    change f s.val = _
    rw [← realizes (r i) s, invariant]
  simp only [H,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,orbit_card]

end RamseySeven.Mark
