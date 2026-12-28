import RamseySeven.OrderEight.Lookup.Planes
import RamseySeven.OrderEight.Coverage.Invariant
import RamseySeven.OrderEight.Coverage.PairCheck

/-! # Triangular masks for sampled graphs -/

noncomputable section
namespace RamseySeven.Lookup
open Comparison Cover Flags

def source (p : Nat) := field p 5 31

def assemble (f : Nat → Bool) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    fun i x => x ||| ((if f i then 1 else 0) <<< i)

theorem assemble_bit (f : Nat → Bool) (n i : Nat) :
    (assemble f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [assemble]
  | succ n ih =>
    change (assemble f n ||| ((if f n then 1 else 0) <<< n)).testBit i = _
    rw [Nat.testBit_or,ih]
    rcases lt_trichotomy i n with h|rfl|h
    · simp [Nat.testBit_shiftLeft,h,Nat.lt_succ_of_lt h,Nat.not_le_of_gt h]
    · cases f i <;> simp
    · have hn : ¬ i < n+1 := by omega
      have hn' : ¬ i < n := by omega
      have hm : 1 < (2 : Nat)^(i-n) := Nat.one_lt_two_pow (by omega)
      rw [Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow (show (if f n then 1 else 0) < 2^(i-n)
        by split <;> omega)]
      simp [hn,hn']

theorem assemble_lt (f : Nat → Bool) (n : Nat) : assemble f n < 2^n := by
  exact Nat.lt_pow_two_of_testBit _ fun i hi => by simp [assemble_bit, Nat.not_lt_of_ge hi]

theorem gathered (g p n : Nat) : gather g p n =
    assemble (fun i => g.testBit (source p i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change gather g p n ||| field g 1 1 (source p n) <<< n = _
    rw [ih,field_one]
    rfl

theorem gather_lt (g p n : Nat) : gather g p n < 2^n := by
  rw [gathered]
  exact assemble_lt _ _

theorem gather_bit (g p : Nat) {i n : Nat} (h : i < n) :
    (gather g p n).testBit i = g.testBit (source p i) := by
  simp [gathered,assemble_bit,h]

theorem same_bits {x y n : Nat} (hx : x < 2^n) (hy : y < 2^n)
    (h : ∀ i < n, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.lt_or_ge i n with l|l
  · exact h i l
  have le := Nat.pow_le_pow_right (show 0 < 2 by decide) l
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

def vertex (v i : Nat) : Fin 8 :=
  ⟨field v 3 7 i, Nat.lt_succ_of_le Nat.and_le_left⟩

def low := vertex 0xd634458d111a21a211040
def high := vertex 0xfffffedb6d6db6491b691

def code (a : G 8) := assemble (fun i => a (low i) (high i)) 28

theorem code_lt (a : G 8) : code a < 2^28 := assemble_lt _ _

theorem code_bit (a : G 8) {i : Nat} (h : i < 28) :
    (code a).testBit i = a (low i) (high i) := by simp [code,assemble_bit,h]

theorem ordered (i : Fin 28) : low i < high i ∧ index (low i) (high i) = i.val := by
  revert i
  decide +kernel

theorem code_graph {g : Nat} (hg : g < 2^28) : code (graph 8 g) = g := by
  apply same_bits (code_lt _) hg
  intro i hi
  obtain ⟨lt,e⟩ := ordered ⟨i,hi⟩
  change low i < high i at lt
  change index (low i) (high i) = i at e
  rw [code_bit _ hi,graph,bne_iff_ne.mpr (ne_of_lt lt),Bool.true_and,edge,
    ite_eq_left (Nat.ble_eq.mpr lt.le),e]
  rfl

theorem code_erase (a : G 8) : code (erase a) = code a := by
  apply same_bits (code_lt _) (code_lt _)
  intro i hi
  have h : low i ≠ high i := ne_of_lt (ordered ⟨i,hi⟩).1
  rw [code_bit _ hi,code_bit _ hi,erase,ite_eq_right h]

theorem code_inv (a : G 8) : code (Catalogue.inv a) = opposite (code a) := by
  have b : opposite (code a) < 2^28 := Nat.xor_lt_two_pow (code_lt a) (by decide)
  apply same_bits (code_lt _) b
  intro i hi
  change _ = (code a ^^^ (2^28-1)).testBit i
  simp only [code_bit _ hi,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Catalogue.inv,Bool.xor_true]

end RamseySeven.Lookup
