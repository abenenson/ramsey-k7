import RamseySeven.Marked.Scoring

/-! # Soundness of the integer test -/

noncomputable section
namespace RamseySeven.Mark
open Comparison Comparison.Flags Comparison.Sampling Comparison.Cover Lookup

def extend (r : Pattern) (i : Nat) := (r ⟨i%7,Nat.mod_lt _ (by decide)⟩).val

@[simp] theorem extend_val (r : Pattern) (i : Member) : extend r i = (r i).val := by
  simp [extend,Nat.mod_eq_of_lt i.isLt]

theorem stats_sum (r f : Nat → Nat) : stats r f = ∑ i : Member, f (r i) :=
  over_sum _ 7

theorem seven_sum (f : Nat → Int) : seven f = ∑ i : Member, f i := by
  have aux (n : Nat) :
      Nat.rec (motive := fun _ => Int) 0 (fun i v => f i + v) n =
        ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,← ih,add_comm _ (f n)]
  exact (aux 7).trans (Fin.sum_univ_eq_sum_range f 7).symm

theorem perMember_sum (r : Nat → Nat) (f : Nat → Int) :
    perMember r f = ∑ i : Member, f (r i) := seven_sum _

theorem partners_sum (r : Nat → Nat) (f : Nat → Nat → Int) :
    partners r f = ∑ i : Member, ∑ j : Member, if i = j then 0 else f (r i) (r j) := by
  simp only [partners,seven_sum,Nat.beq_eq,Fin.ext_iff]

theorem total_move (t : Ticket) (r s : Nat → Nat) (e : Nat) (π : Equiv.Perm Member)
    (same : ∀ i : Member, r i = s (π i)) : total t r e = total t s e := by
  have cnt (f : Nat → Nat) : stats r f = stats s f := by
    rw [stats_sum,stats_sum,← Equiv.sum_comp π (fun i : Member => f (s i))]
    simp only [same]
  have one (f : Nat → Int) : perMember r f = perMember s f := by
    rw [perMember_sum,perMember_sum,← Equiv.sum_comp π (fun i : Member => f (s i))]
    simp only [same]
  have both (f : Nat → Nat → Int) : partners r f = partners s f := by
    rw [partners_sum,partners_sum]
    apply Fintype.sum_equiv π
    intro i
    apply Fintype.sum_equiv π
    intro j
    simp only [same,π.apply_eq_iff_eq]
  simp only [total,squares,hit,agree,overlap,cnt,one,both]

def report (t : Ticket) (r : Pattern) (e : Triple) : ℝ :=
  (total t (extend r) e : ℝ)

theorem report_perm (t : Ticket) (r : Pattern) (e : Triple) (π : Equiv.Perm Member) :
    report t (r ∘ π) e = report t r e := by
  unfold report
  rw [total_move t _ (extend r) _ π (by intro i; simp)]

theorem result_eq (t : Ticket) (i : Context) :
    (result t i : ℝ) = (copies (family i) : ℝ) * report t (family i) (outside i) := by
  dsimp only [result]
  rw [frequency_eq,Int.cast_mul,Int.cast_natCast]
  have h : total t (field (raw i) 3 7) (outside i) =
      total t (extend (family i)) (outside i) := by
    apply total_move _ _ _ _ (Equiv.refl _)
    intro j
    rw [extend_val]
    rfl
  exact congrArg (fun a : Int => (copies (family i) : ℝ) * a) h

theorem score_nonneg {t : Ticket} {A : Nat → Int} {c : Nat → Nat}
    {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}
    (hp : Law p) (hb : Catalogue.Symmetric b)
    (h : Span (cycleTest c) 0 27456) (ok : Span (testScore c t A) 0 27456) :
    0 ≤ observed p b (report t) := by
  apply cancel hp hb _ (report_perm t) c h (fun i => (A i : ℝ))
  intro i
  have l : A (advance c i) - A i ≤ result t i := of_decide_eq_true (ok i (Nat.zero_le _) i.isLt)
  rw [← result_eq]
  exact_mod_cast l

end RamseySeven.Mark
