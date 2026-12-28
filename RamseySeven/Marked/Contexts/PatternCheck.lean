import RamseySeven.Marked.Contexts.Histogram
import RamseySeven.OrderEight.Coverage.PairCheck
import RamseySeven.OrderEight.Lookup.Lookup

/-! # Checking the finite census of three-bit patterns -/

noncomputable section
namespace RamseySeven.Mark
open Comparison.Cover Lookup

def row (w : Nat) (i : Member) : Triple :=
  ⟨field w 3 7 i, Nat.lt_succ_of_le Nat.and_le_left⟩

def entry (book : Nat) (i : Nat) := field book 43 0x7ffffffffff i
def prefixSum (book i : Nat) := Nat.shiftRight (entry book i) 21

def codeOf (w : Nat) := over (fun i => Nat.shiftLeft 1 (Nat.mul 3 (field w 3 7 i))) 7
def howMany (w x : Nat) := over (fun i => if Nat.beq (field w 3 7 i) x then 1 else 0) 7

def productOf (f : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 1 fun i v => Nat.mul (f i) v

def frequency (w : Nat) :=
  Nat.div 5040 (productOf (fun x => Nat.factorial (howMany w x)) 8)

def checkEntry (book i : Nat) :=
  let w := entry book i
  Nat.beq (prefixSum book (Nat.add i 1)) (Nat.add (prefixSum book i) (frequency w)) &&
    (Nat.beq i 0 || Nat.ble (Nat.add (codeOf (entry book (Nat.sub i 1))) 1) (codeOf w))

theorem over_sum (f : Nat → Nat) (n : Nat) :
    over f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [over]
  | succ n ih =>
    change f n + over f n = _
    rw [Finset.sum_range_succ,ih,add_comm]

theorem productOf_eq (f : Nat → Nat) (n : Nat) :
    productOf f n = ∏ i : Fin n, f i := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero => simp [productOf]
  | succ n ih =>
    change f n * productOf f n = _
    rw [Finset.prod_range_succ,ih,mul_comm]

theorem codeOf_eq (w : Nat) : codeOf w = signature (row w) := by
  unfold signature codeOf
  rw [over_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (1 : Nat) <<< (3 * (row w i).val) = 8 ^ (row w i).val
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rfl

theorem howMany_eq (w : Nat) (t : Triple) : howMany w t = multiplicity (row w) t := by
  unfold howMany multiplicity
  rw [over_sum,Fintype.card_subtype]
  simp only [Nat.beq_eq, Fin.ext_iff, row, Finset.sum_boole,Nat.cast_id]

theorem frequency_eq (w : Nat) : frequency w = copies (row w) := by
  unfold frequency copies symmetries
  rw [productOf_eq]
  simp only [howMany_eq]
  rfl

def representative (book : Nat) (i : Fin 3432) := row (entry book i)

theorem complete_book {book : Nat} (first : prefixSum book 0 = 0)
    (last : prefixSum book 3432 = 2097152)
    (ok : Span (checkEntry book) 0 3432) :
    Function.Injective (signature ∘ representative book) ∧
    ∑ i, copies (representative book i) = 2097152 := by
  have valid (i : Nat) (hi : i < 3432) := ok i (Nat.zero_le _) hi
  simp only [checkEntry,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at valid
  constructor
  · apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := ((valid i.succ i.succ.isLt).2.resolve_left (show i.val+1 ≠ 0 by omega))
    change codeOf (entry book i) < codeOf (entry book (i.val+1)) at h
    rw [codeOf_eq, codeOf_eq] at h
    exact h
  · have aux (n : Nat) (hn : n ≤ 3432) :
        ∑ i ∈ Finset.range n, copies (row (entry book i)) = prefixSum book n := by
      induction n with
      | zero => simp [first]
      | succ n ih =>
        rw [Finset.sum_range_succ,ih (by omega),← frequency_eq]
        exact (valid n hn).1.symm
    exact (Fin.sum_univ_eq_sum_range (fun i => copies (row (entry book i))) _).trans
      ((aux _ (by decide)).trans last)

end RamseySeven.Mark
