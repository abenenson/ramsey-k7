import RamseySeven.Sampling.Reduction

/-! # A minority-colour diagonal for the finite estimate

Each collision of two specified positions fixes the colour and restricts
the other five positions. Only the auxiliary sampling law uses the new loops.
-/

noncomputable section
open scoped Classical
namespace RamseySeven
open Comparison Catalogue Finset

variable {n : ℕ} (b : Fin n → Fin n → Bool)

private def fans (x : Fin n) (c : Bool) := (univ.erase x).filter fun y => b x y = c

/-- Use a less frequent incident colour for each loop. -/
def minority (x y : Fin n) : Bool :=
  if x = y then decide ((fans b x true).card ≤ (fans b x false).card) else b x y

private theorem symmetric (hb : Symmetric b) : Symmetric (minority b) := by
  intro x y
  by_cases h : x = y
  · rw [h]
  simp [minority,h,Ne.symm h,hb x y]

private theorem unchanged : density (minority b) = fraction b := by
  have h : monoSet (minority b) = monoSet b := by
    funext s
    apply propext
    unfold monoSet
    exact exists_congr fun c => forall_congr' fun i => forall_congr' fun _ =>
      forall_congr' fun j => forall_congr' fun _ => forall_congr' fun h => by
        simp [minority,h]
  unfold fraction density
  rw [h]

private def hood (x : Fin n) := insert x (fans b x (minority b x x))

private theorem sparse (x : Fin n) : (hood b x).card ≤ (n+1)/2 := by
  have eq : (fans b x true).card + (fans b x false).card = n-1 := by
    simpa [fans,card_erase_of_mem] using
      card_filter_add_card_filter_not (s := univ.erase x) (fun y => b x y = true)
  have hn := x.isLt
  unfold hood
  apply (card_insert_le _ _).trans
  simp only [minority,ite_true]
  by_cases h : (fans b x true).card ≤ (fans b x false).card
  · rw [decide_eq_true h]
    omega
  rw [decide_eq_false h]
  omega

private def pairs := (univ : Finset (Fin 7 × Fin 7)).filter fun p => p.1 < p.2

private def box (p : Fin 7 × Fin 7) (x : Fin n) : Finset (Fin 7 → Fin n) :=
  Fintype.piFinset fun k => if k = p.1 ∨ k = p.2 then {x} else hood b x

private theorem smallBox (p : Fin 7 × Fin 7) (hp : p ∈ pairs) (x : Fin n) :
    (box b p x).card ≤ ((n+1)/2)^5 := by
  have ne := (mem_filter.mp hp).2.ne
  have e : p.2 ∈ (univ : Finset (Fin 7)).erase p.1 := by simp [Ne.symm ne]
  rw [box,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ p.1),
    ← mul_prod_erase _ _ e]
  have aux : ∀ k ∈ (univ.erase p.1).erase p.2, ¬(k = p.1 ∨ k = p.2) := by
    intro k hk
    exact not_or.mpr ⟨(mem_erase.mp (mem_erase.mp hk).2).1,(mem_erase.mp hk).1⟩
  simp only [true_or,or_true,ite_true,card_singleton,one_mul]
  apply le_trans _ (Nat.pow_le_pow_left (sparse b x) 5)
  rw [prod_congr rfl (fun k hk => congrArg Finset.card (ite_eq_right (aux k hk))),prod_const,
    card_erase_of_mem e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

private theorem badCount :
    ∑ f ∈ (univ : Finset (Fin 7 → Fin n)) \ inj7 n, yes (monoTuple (minority b) f)
      ≤ (21:ℝ)*n*(((n+1)/2 : ℕ) : ℝ)^5 := by
  let bad := (univ \ inj7 n).filter (monoTuple (minority b))
  have cover : bad ⊆ pairs.biUnion (fun p => univ.biUnion (box b p)) := by
    intro f hf
    obtain ⟨h,hf⟩ := mem_filter.mp hf
    have ne : ¬Function.Injective f := by simpa [inj7] using (mem_sdiff.mp h).2
    unfold Function.Injective at ne
    push Not at ne
    obtain ⟨i,j,eq,ne⟩ := ne
    have ex : ∃ i j, i < j ∧ f i = f j := by
      rcases ne.lt_or_gt with lt|lt
      · exact ⟨i,j,lt,eq⟩
      exact ⟨j,i,lt,eq.symm⟩
    obtain ⟨i,j,lt,e⟩ := ex
    refine mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,lt⟩,
      mem_biUnion.mpr ⟨f i,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩⟩
    intro k
    change f k ∈ if k = i ∨ k = j then {f i} else hood b (f i)
    split
    · next h => rcases h with rfl|rfl <;> simp [e]
    next h =>
      by_cases he : f k = f i
      · exact mem_insert.mpr (.inl he)
      have same : minority b (f i) (f k) = minority b (f i) (f j) := by
        have ik := Ne.symm (not_or.mp h).1
        rcases hf with a|a
        · exact (a i k ik).trans (a i j lt.ne).symm
        have u := a i k ik
        have v := a i j lt.ne
        simp only [inv,Bool.not_eq_true'] at u v
        exact u.trans v.symm
      rw [← e] at same
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,?_⟩))
      exact (ite_eq_right (Ne.symm he) : minority b (f i) (f k) = _).symm.trans same
  have bound : bad.card ≤ 21*n*((n+1)/2)^5 := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    apply le_trans (sum_le_sum (g := fun _ => n*((n+1)/2)^5) fun p hp =>
      card_biUnion_le.trans ((sum_le_sum (fun x _ => smallBox b p hp x)).trans ?_))
    · simp [show pairs.card = 21 by decide +kernel, mul_assoc]
    simp
  simp only [yes,sum_boole]
  exact_mod_cast bound

/-- Without-replacement weight of the collision-free tuples. -/
def distinctWeight (n : ℕ) : ℝ := (n.descFactorial 7 : ℝ) / n^7

/-- Union bound for collisions compatible with monochromaticity. -/
def loopLoss (n : ℕ) : ℝ := 21/n * ((((n+1)/2 : ℕ) : ℝ)/n)^5

theorem minority_bound (hn : 7 ≤ n) (hb : Symmetric b) :
    mono (bit (minority b)) (uniform n) 7 ≤ distinctWeight n * fraction b + loopLoss n := by
  have n0 : 0 < n := by omega
  have h0 : (0:ℝ) < n := by positivity
  have h1 : 0 < (n.choose 7 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  apply le_of_mul_le_mul_right _ (pow_pos h0 7)
  rw [iid_total (symmetric b hb) n0,← sum_sdiff (subset_univ (inj7 n)),
    add_comm (∑ _f ∈ _ , _),ordered_good,← unchanged b,add_mul]
  apply add_le_add
  · unfold density distinctWeight
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    exact le_of_eq (by field_simp)
  apply (badCount b).trans
  unfold loopLoss
  exact le_of_eq (by field_simp)

theorem Exclusion.minority_finite {L : ℝ} (ex : Exclusion L) (hn : 7 ≤ n)
    (hb : Symmetric b) : L < distinctWeight n * fraction b + loopLoss n :=
  (ex.iid (symmetric b hb) (uniform_law (by omega))).trans_le (minority_bound b hn hb)

end RamseySeven
