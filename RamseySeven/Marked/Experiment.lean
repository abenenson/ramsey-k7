-- Modified from jamesal1/ramsey_proofs
-- at 1f1bdfb46169602c71b3578d67855ac70e975eb0 (Apache-2.0). See NOTICE.
-- c89d/lean/PairMoments.lean
import RamseySeven.Marked.Draws
import RamseySeven.Marked.Overlaps

/-! # Replacing the random ordered members by two fixed positions

The transposition argument follows jamesal1, c89d/lean/PairMoments.lean
(Apache-2.0, see NOTICE).
-/

noncomputable section
namespace RamseySeven.Mark
open Comparison Catalogue Flags Sampling Finset
open scoped Classical

variable {α : Type} [Fintype α] (p : α → ℝ) (b : Graph α)

def trial (F : α → α → α → ℝ) :=
  E p fun y => E p fun z => E p fun w => F y z w

theorem trial_add (F G : α → α → α → ℝ) :
    trial p (fun y z w => F y z w + G y z w) = trial p F + trial p G := by
  simp only [trial,E_add]

theorem trial_sub (F G : α → α → α → ℝ) :
    trial p (fun y z w => F y z w - G y z w) = trial p F - trial p G := by
  simp only [trial,E_sub]

theorem trial_mul (a : ℝ) (F : α → α → α → ℝ) :
    trial p (fun y z w => a * F y z w) = a * trial p F := by
  simp only [trial,E_mul]

theorem trial_sum {ι : Type} (s : Finset ι) (F : ι → α → α → α → ℝ) :
    trial p (fun y z w => ∑ i ∈ s, F i y z w) = ∑ i ∈ s, trial p (F i) := by
  simp only [trial,E_sum]

theorem observed_eq (U : Pattern → Triple → ℝ) :
    observed p b U = clique b p fun q => trial p fun y z w =>
      U (marks b q y z w) (encode (b y z) (b y w) (b z w)) := by
  rw [observed,disjoint]
  unfold clique
  congr 1
  funext q
  rw [draw_triple]
  change E p (fun y => E p fun z => E p fun w => yes (full b q) *
    U (marks b q y z w) (encode (b y z) (b y w) (b z w))) = _
  simp only [E_mul,trial]

theorem move_pair {i j : Member} (h : i ≠ j) :
    ∃ π : Equiv.Perm Member, π 0 = i ∧ π 1 = j := by
  let σ := Equiv.swap 0 i
  have e : σ 0 = i := Equiv.swap_apply_left _ _
  have l : i ≠ σ 1 := e ▸ σ.injective.ne (by decide : (0 : Member) ≠ 1)
  refine ⟨σ.trans (Equiv.swap (σ 1) j), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply,e,Equiv.swap_apply_of_ne_of_ne l h]

theorem choose_one (F : (Member → α) → Member → ℝ)
    (h : ∀ q (π : Equiv.Perm Member), F (q ∘ π) 0 = F q (π 0)) :
    clique b p (fun q => ∑ i, F q i) = 7 * clique b p (fun q => F q 0) := by
  rw [clique_sum]
  have e (i) : clique b p (fun q => F q i) = clique b p (fun q => F q 0) := by
    rw [← clique_perm b p (fun q => F q 0) (Equiv.swap 0 i)]
    simp only [h,Equiv.swap_apply_left]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem choose_two (F : α → α → ℝ) :
    clique b p (fun q : Member → α => ∑ i : Member, ∑ j ∈ univ.erase i, F (q i) (q j)) =
      42 * clique b p (fun q : Member → α => F (q 0) (q 1)) := by
  let a := clique b p (fun q : Member → α => F (q 0) (q 1))
  have e (i j : Member) (h : i ≠ j) :
      clique b p (fun q : Member → α => F (q i) (q j)) = a := by
    obtain ⟨π,hi,hj⟩ := move_pair h
    exact (show clique b p (fun q : Member → α => F (q i) (q j)) =
        clique b p (fun q : Member → α => F ((q ∘ π) 0) ((q ∘ π) 1)) by
        simp only [Function.comp_apply,hi,hj]).trans
      (clique_perm b p (fun q : Member → α => F (q 0) (q 1)) π)
  simp only [clique_sum]
  calc
    _ = ∑ i : Member, ∑ _j ∈ univ.erase i, a :=
        sum_congr rfl fun i _ => sum_congr rfl fun j hj => e i j (mem_erase.mp hj).1.symm
    _ = 42 * a := by simp [card_erase_of_mem]; ring

omit [Fintype α] in
theorem size_perm (q : Member → α) (y : α) (π : Equiv.Perm Member) :
    size (mask b (q ∘ π) y) = size (mask b q y) :=
  Equiv.sum_comp π (mask b q y)

def single (t : Ticket) (q : Member → α) (i : Member) :=
  trial p fun y z w => (incident t (size (mask b q y)) (edges b y z w)
    (three (b (q i) y) (b (q i) z) (b (q i) w)) : ℝ)

def double (t : Ticket) (x x' : α) :=
  trial p fun y z w => (cubic t.b (three (b x y) (b x z) (b x w))
    (three (b x' y) (b x' z) (b x' w)) : ℝ)

def oppositeCost (t : Ticket) (q : Member → α) :=
  trial p fun y z w => (charge t.b (size (mask b q y)) (size (mask b q z)) (edges b y z w) : ℝ)

def gramCost (t : Ticket) (q : Member → α) :=
  trial p fun y z w => (squares t (sample b q y z w) (edges b y z w) : ℝ)

def PairOK (t : Ticket) := ∀ i j : Triple, t.pair i j = cubic t.b i j

omit [Fintype α] in
theorem partners_erase (t : Ticket) (ht : PairOK t) (q : Member → α) (y z w : α) :
    (partners (sample b q y z w) t.pair : ℝ) =
      ∑ i, ∑ j ∈ univ.erase i, (cubic t.b
        (three (b (q i) y) (b (q i) z) (b (q i) w))
        (three (b (q j) y) (b (q j) z) (b (q j) w)) : ℝ) := by
  rw [partners_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_sum,← add_sum_erase _ _ (mem_univ i)]
  simp only [ite_true,Int.cast_zero,zero_add,sample_val]
  refine sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (mem_erase.mp hj).1.symm]
  exact congrArg Int.cast (ht (marks b q y z w i) (marks b q y z w j))

theorem report_eq (hp : Law p) (t : Ticket) (ht : PairOK t) :
    observed p b (report t) =
      42 * (clique b p (fun q => single p b t q 0) -
        clique b p (fun q : Member → α => double p b t (q 0) (q 1)) -
        (clique b p (oppositeCost p b t) + clique b p (gramCost p b t) +
        clique b p (fun _ : Member → α => (t.b 236 : ℝ)))) := by
  rw [observed_eq]
  have h (q : Member → α) (y z w : α) :
      report t (marks b q y z w) (encode (b y z) (b y w) (b z w)) =
        6 * (∑ i : Member, (incident t (size (mask b q y)) (edges b y z w)
          (three (b (q i) y) (b (q i) z) (b (q i) w)) : ℝ)) -
        (∑ i, ∑ j ∈ univ.erase i, (cubic t.b
          (three (b (q i) y) (b (q i) z) (b (q i) w))
          (three (b (q j) y) (b (q j) z) (b (q j) w)) : ℝ)) -
        ((charge t.b (size (mask b q y)) (size (mask b q z)) (edges b y z w) : ℝ) +
         (squares t (sample b q y z w) (edges b y z w) : ℝ) + (t.b 236 : ℝ)) * 42 := by
    change (total t (sample b q y z w) (edges b y z w) : ℝ) = _
    simp only [total,perMember_sum,hit0,hit1,sample_val,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_sum,Int.cast_ofNat,partners_erase b t ht,mul_comm (42 : ℝ)]
  have perm (q : Member → α) (π : Equiv.Perm Member) :
      single p b t (q ∘ π) 0 = single p b t q (π 0) := by
    simp only [single,size_perm,Function.comp_apply]
  have c : trial p (fun _ _ _ => (t.b 236 : ℝ)) = (t.b 236 : ℝ) := by
    simp only [trial,E_const hp]
  simp only [h,mul_comm _ (42 : ℝ),trial_sub,trial_add,trial_mul,trial_sum,c]
  change clique b p (fun q => 6 * (∑ i, single p b t q i) -
    (∑ i, ∑ j ∈ univ.erase i, double p b t (q i) (q j)) -
    42 * (oppositeCost p b t q + gramCost p b t q + (t.b 236 : ℝ))) = _
  rw [clique_sub,clique_sub,clique_mul,choose_one p b _ perm,choose_two,clique_mul,
    clique_add,clique_add]
  ring

theorem marked_bound (hp : Law p) (hb : Symmetric b) (t : Ticket) (ht : PairOK t)
    (h : 0 ≤ observed p b (report t)) :
    clique b p (fun q : Member → α => double p b t (q 0) (q 1)) +
      clique b p (oppositeCost p b t) + K (bit b) p 7 * (t.b 236 : ℝ) ≤
        clique b p (fun q => single p b t q 0) := by
  have g : 0 ≤ clique b p (gramCost p b t) := by
    rw [← show clique b p (fun _ : Member → α => 0) = 0 from (clique_const hb p 0).trans (mul_zero _)]
    apply clique_mono hp
    intro q _
    exact sum_nonneg fun y _ => mul_nonneg (hp.1 y) (squares_mean b q y t p)
  rw [report_eq p b hp t ht,clique_const hb] at h
  linarith

end RamseySeven.Mark
