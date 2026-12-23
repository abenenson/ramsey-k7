import Init

/-! # Carry-free multiplication of packed 384-bit lanes -/

noncomputable section
namespace Batch
set_option exponentiation.threshold 512
def B : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def cut (x i : Nat) := Nat.shiftRight x (Nat.mul 384 i)
def digit (x i : Nat) := Nat.mod (cut x i) B
def mac (x a z : Nat) := Nat.add (Nat.mul x a) z

theorem cut_zero (x : Nat) : cut x 0 = x := by
  change x >>> (384*0) = x
  simp

theorem cut_succ (x i : Nat) : cut x (i+1) = cut x i / B := by
  change x >>> (384*(i+1)) = (x >>> (384*i)) / 2^384
  rw [Nat.mul_succ, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (x >>> _) 384]

theorem cut_step (x i : Nat) : digit x i + B * cut x (i+1) = cut x i := by
  rw [cut_succ]
  exact Nat.mod_add_div _ _

theorem mac_digit (x a z i : Nat)
    (h : ∀ j, j ≤ i → digit x j * a + digit z j < B) :
    digit (mac x a z) i = digit x i * a + digit z i := by
  have step (j : Nat) : cut x j * a + cut z j =
      digit x j * a + digit z j + B*(cut x (j+1) * a + cut z (j+1)) := by
    conv => lhs; rw [← cut_step x j, ← cut_step z j]
    rw [Nat.add_mul,Nat.mul_add B, Nat.mul_assoc]
    ac_rfl
  have aux (j : Nat) (hj : j ≤ i) : cut (mac x a z) j = cut x j * a + cut z j := by
    induction j with
    | zero => simp only [cut_zero]; rfl
    | succ j ih =>
      rw [cut_succ, ih (by omega), step, Nat.add_mul_div_left _ _ (show 0 < B by decide),
        Nat.div_eq_of_lt (h j (by omega)), Nat.zero_add]
  change cut (mac x a z) i % B = _
  rw [aux i (by omega), step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h i (by omega))]

def lanes (w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ v => mac v B 0xfffffffffff) w

theorem lane_bound (w j : Nat) : digit (lanes w) j < 2^44 := by
  induction w generalizing j with
  | zero =>
    change (0 : Nat) >>> (384*j) % B < _
    simp
  | succ w ih =>
    have e : lanes (w+1) = 0xfffffffffff + B * lanes w := by
      change lanes w * B + _ = _
      rw [Nat.mul_comm, Nat.add_comm]
    cases j with
    | zero =>
      rw [digit, cut_zero,e]
      change (_ + _ * _) % B < _
      rw [Nat.add_mul_mod_self_left]
      decide
    | succ j =>
      have eq : cut (lanes (w+1)) (j+1) = cut (lanes w) j := by
        induction j with
        | zero =>
          rw [cut_succ,cut_zero,cut_zero,e,Nat.add_mul_div_left _ _ (show 0 < B by decide)]
          exact Nat.zero_add _
        | succ j hyp => rw [cut_succ, hyp, cut_succ]
      simpa only [digit,eq] using ih j

def clean (w x : Nat) := Nat.beq (Nat.land x (lanes w)) x
theorem clean_bound {w x : Nat} (h : clean w x = true) (j : Nat) : digit x j < 2^44 := by
  have e : x &&& lanes w = x := Nat.beq_eq.mp h
  apply Nat.lt_of_le_of_lt _ (lane_bound w j)
  conv => lhs; rw [← e]
  change ((x &&& lanes w) >>> (384*j)) % 2^384 ≤ (lanes w >>> (384*j)) % 2^384
  rw [Nat.shiftRight_and_distrib, ← Nat.and_two_pow_sub_one_eq_mod,
      ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
  exact Nat.and_le_right

def dot (f : Nat → Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ z => mac x (f x) z)

def Cells (w : Nat) (xs : List Nat) : Bool :=
  Nat.ble xs.length 255 && xs.all (clean w)

theorem dot_ok {w : Nat} {xs : List Nat} (h : Cells w xs = true)
    (f : Nat → Nat) (hf : ∀ x ∈ xs, f x < 2^44) (j : Nat) :
    digit (dot f xs) j = (xs.map (fun x => digit x j * f x)).sum ∧
    digit (dot f xs) j ≤ xs.length * 2^88 := by
  induction xs generalizing j with
  | nil =>
    change (0 : Nat) >>> (384*j) % B = _ ∧ (0 : Nat) >>> (384*j) % B ≤ _
    simp
  | cons x xs ih =>
    simp only [Cells,Bool.and_eq_true,Nat.ble_eq,List.length_cons,List.all_cons] at h
    have sub : Cells w xs = true := by
      simp only [Cells,Bool.and_eq_true,Nat.ble_eq]
      exact ⟨by omega, h.2.2⟩
    have lo := ih sub (fun t ht => hf t (by simp [ht]))
    have bd (i : Nat) : digit x i * f x ≤ 2^88 :=
      Nat.mul_le_mul (n₂ := 2^44) (m₂ := 2^44) (Nat.le_of_lt (clean_bound h.2.1 i))
        (Nat.le_of_lt (hf x (by simp)))
    have cap (i : Nat) (_ : i ≤ j) : digit x i * f x + digit (dot f xs) i < B := by
      have := bd i
      have := (lo i).2
      unfold B
      omega
    change digit (mac x (f x) (dot f xs)) j = _ ∧ digit (mac x (f x) (dot f xs)) j ≤ _
    rw [mac_digit _ _ _ _ cap, List.map_cons,List.sum_cons,List.length_cons]
    exact ⟨congrArg (_ + ·) (lo j).1, by have := (lo j).2; have := bd j; omega⟩

end Batch
