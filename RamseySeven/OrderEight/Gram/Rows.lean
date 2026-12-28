import RamseySeven.OrderEight.Gram.Host

/-! # Packed rows for three independent Gram matrices

Each lane is wide enough for three shifted scalar products. An offset at
bit 96 of each 128-bit subfield permits unsigned summation. The verifier
checks the factors and every proposed row by whole-word arithmetic.
-/

noncomputable section
namespace Gram
open Batch
set_option exponentiation.threshold 512

def pad : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 fun _ v => mac v B 1

theorem pad_digit {j w : Nat} (h : j < w) : digit (pad w) j = 1 := by
  induction w generalizing j with
  | zero => omega
  | succ w ih =>
    have e : pad (w+1) = 1 + B * pad w := by
      change pad w * B + _ = _
      rw [Nat.mul_comm, Nat.add_comm]
    cases j with
    | zero =>
      rw [digit, cut_zero, e]
      change (_ + _ * _) % B = _
      rw [Nat.add_mul_mod_self_left]
      decide
    | succ j =>
      have eq : cut (pad (w+1)) (j+1) = cut (pad w) j := by
        clear h
        induction j with
        | zero =>
          rw [cut_succ,cut_zero,cut_zero,e,Nat.add_mul_div_left _ _ (show 0 < B by decide)]
          exact Nat.zero_add _
        | succ j hyp => rw [cut_succ, hyp, cut_succ]
      simpa only [digit,eq] using ih (j := j) (by omega)

private theorem subtract (x y j : Nat) (ge : y ≤ x)
    (h : ∀ k ≤ j, digit y k ≤ digit x k) :
    digit (x-y) j + digit y j = digit x j := by
  have step (k : Nat) (hk : k ≤ j) : cut y k ≤ cut x k ∧
      cut (x-y) k + cut y k = cut x k := by
    induction k with
    | zero => simp only [cut_zero, ge, Nat.sub_add_cancel, and_self]
    | succ k ih =>
      have := (ih (by omega)).2
      have := h k (by omega)
      have := cut_step x k
      have := cut_step y k
      have := cut_step (x-y) k
      have : digit (x-y) k < B := Nat.mod_lt _ (by decide)
      have : digit x k < B := Nat.mod_lt _ (by decide)
      unfold B at *
      omega
  have := (step j (by omega)).2
  have := h j (by omega)
  have := cut_step x j
  have := cut_step y j
  have := cut_step (x-y) j
  have : digit (x-y) j < B := Nat.mod_lt _ (by decide)
  have : digit x j < B := Nat.mod_lt _ (by decide)
  unfold B at *
  omega

private theorem sum_cap {xs : List Nat} {w : Nat} (ok : Cells w xs = true) (j : Nat) :
    digit (sums xs) j ≤ xs.length * 2^44 := by
  rw [sums, (dot_ok ok (fun _ => 1) (by intros; decide) j).1]
  simp only [Cells, Bool.and_eq_true, List.all_eq_true] at ok
  replace ok := ok.2
  have h := ok
  clear ok
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := ih (fun z hz => h z (by simp [hz]))
    have := clean_bound (h x (by simp)) j
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_one] at h₁ ⊢
    omega

def offset : Nat := 0x1000000000000000000000000
def radix : Nat := 0x100000000000000000000000000000000

def pos (w : Nat) (xs : List Nat) (i : Nat) :=
  mac (pad w) (Nat.add offset (Nat.shiftLeft xs.length 86)) (row xs i)
def neg (w : Nat) (xs : List Nat) (i : Nat) :=
  Nat.shiftLeft (mac (pad w) (digit (sums xs) i) (sums xs)) 43

def centered (w : Nat) (xs : List Nat) (i : Nat) := Nat.sub (pos w xs i) (neg w xs i)

private theorem bounds {xs : List Nat} {w : Nat} (ok : Cells w xs = true)
    (i j : Nat) (hj : j < w) :
    digit (pos w xs i) j = offset + xs.length * 2^86 + digit (row xs i) j ∧
    digit (neg w xs i) j = (digit (sums xs) i + digit (sums xs) j) * 2^43 ∧
    digit (neg w xs i) j ≤ digit (pos w xs i) j ∧ digit (pos w xs i) j < 2^98 := by
  have len : xs.length ≤ 255 := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp ok).1
  have r (k : Nat) : digit (row xs i) k ≤ xs.length * 2^88 :=
    (dot_ok ok (fun x => digit x i) (by
      simp only [Cells, Bool.and_eq_true, List.all_eq_true] at ok
      exact fun x hx => clean_bound (ok.2 x hx) i) k).2
  have s := sum_cap ok i
  have p : digit (pos w xs i) j = offset + xs.length * 2^86 + digit (row xs i) j := by
    change digit (mac _ (offset + (xs.length <<< 86)) _) _ = _
    rw [Nat.shiftLeft_eq, mac_digit, pad_digit hj, Nat.one_mul]
    intro k hk
    rw [pad_digit (show k < w by omega), Nat.one_mul]
    have := r k
    unfold B offset
    omega
  have sub (k : Nat) (hk : k < w) :
      digit (mac (pad w) (digit (sums xs) i) (sums xs)) k =
        digit (sums xs) i + digit (sums xs) k := by
    rw [mac_digit, pad_digit hk, Nat.one_mul]
    intro t ht
    rw [pad_digit (show t < w by omega),Nat.one_mul]
    have := sum_cap ok t
    unfold B
    omega
  have n : digit (neg w xs i) j = (digit (sums xs) i + digit (sums xs) j) * 2^43 := by
    change digit (mac _ _ _ <<< 43) _ = _
    rw [Nat.shiftLeft_eq, ← Nat.add_zero (_ * _)]
    change digit (mac (mac _ _ _) _ 0) _ = _
    have z (k : Nat) : digit 0 k = 0 := by change (0 : Nat) >>> (384*k) % B = _; simp
    rw [mac_digit, sub j hj, z, Nat.add_zero]
    intro k hk
    rw [sub k (by omega), z]
    have := sum_cap ok k
    unfold B
    omega
  refine ⟨p,n,?_⟩
  rw [p,n]
  have := sum_cap ok j
  have := r j
  unfold offset
  omega

theorem centered_spec {xs : List Nat} {w : Nat} (ok : Cells w xs = true)
    {i j : Nat} (ge : neg w xs i ≤ pos w xs i) (hj : j < w) :
    (digit (centered w xs i) j : Int) = offset + exactDot xs i j ∧
    digit (centered w xs i) j < 2^98 := by
  have eq : digit (centered w xs i) j + digit (neg w xs i) j = digit (pos w xs i) j :=
    subtract _ _ _ ge (fun k hk => (bounds ok i k (by omega)).2.2.1)
  obtain ⟨a,b,_,c⟩ := bounds ok i j hj
  rw [← decode ok]
  unfold center bias
  omega

end Gram
