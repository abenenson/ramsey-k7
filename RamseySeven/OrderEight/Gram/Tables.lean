import RamseySeven.OrderEight.Gram.Rows

/-! # Row verifier for simultaneous Gram lookups -/

noncomputable section
namespace Gram
open Batch
set_option exponentiation.threshold 512

structure Tables where
  width : Nat
  xs : List Nat
  ys : List Nat
  zs : List Nat
  matrix : Nat → Nat

def triple (x y z : Nat) := mac (mac z radix y) radix x

def Tables.test (t : Tables) (i : Nat) :=
  let w := t.width
  Nat.ble (neg w t.xs i) (pos w t.xs i) &&
  Nat.ble (neg w t.ys i) (pos w t.ys i) &&
  Nat.ble (neg w t.zs i) (pos w t.zs i) &&
  Nat.beq (t.matrix i)
    (triple (centered w t.xs i) (centered w t.ys i) (centered w t.zs i))

def checkRows (t : Tables) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true fun i prev => t.test i && prev

def verified (t : Tables) :=
  Nat.ble 1 t.width && Cells t.width t.xs && Cells t.width t.ys && Cells t.width t.zs &&
    checkRows t t.width

theorem tested {t : Tables} {n : Nat} (ok : checkRows t n = true)
    {i : Nat} (lt : i < n) : t.test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (t.test n && checkRows t n) = true at ok
    rw [Bool.and_eq_true] at ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
    · exact ih ok.2 h
    exact ok.1

theorem triple_digit (x y z j : Nat)
    (small : ∀ k ≤ j, digit x k < 2^98 ∧ digit y k < 2^98 ∧ digit z k < 2^98) :
    digit (triple x y z) j = triple (digit x j) (digit y j) (digit z j) := by
  have inner (k : Nat) (hk : k ≤ j) :
      digit (mac z radix y) k = digit z k * radix + digit y k := by
    apply mac_digit
    intro i hi
    obtain ⟨_,_,_⟩ := small i (by omega)
    unfold radix B
    omega
  unfold triple
  rw [mac_digit, inner j (by omega)]
  · rfl
  intro i hi
  rw [inner i hi]
  obtain ⟨_,_,_⟩ := small i hi
  unfold radix B
  omega

/-- Linear encoding of three signed sums with a common term count. -/
def encode (x y z n : Int) : Int :=
  x + offset * n + radix * (y + offset * n + radix * (z + offset * n + radix * n))

def Tables.valAt (t : Tables) (f : Tables → List Nat) (i j : Nat) :=
  exactDot (f t) (i % t.width) (j % t.width)

def Tables.item (t : Tables) (i j : Nat) :=
  Nat.add B (digit (canon t.matrix (Nat.mod i t.width)) (Nat.mod j t.width))

def Respects (a b c : Int) (x : Nat) : Prop :=
  (x : Int) = encode a b c 1 ∧
  (-offset ≤ a ∧ a ≤ offset * 3) ∧ (-offset ≤ b ∧ b ≤ offset * 3) ∧
    (-offset ≤ c ∧ c ≤ offset * 3)

theorem verify_entry {t : Tables} (h : verified t = true) (i j : Nat) :
    Respects (t.valAt Tables.xs i j) (t.valAt Tables.ys i j)
      (t.valAt Tables.zs i j) (t.item i j) := by
  simp only [verified,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hw,hx⟩,hy⟩,hz⟩,hc⟩ := h
  have e := tested hc (Nat.mod_lt i hw)
  simp only [Tables.test,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at e
  obtain ⟨⟨⟨ex,ey⟩,ez⟩,eq⟩ := e
  have hj := Nat.mod_lt j hw
  have ax := centered_spec hx ex hj
  have ay := centered_spec hy ey hj
  have az := centered_spec hz ez hj
  change Respects _ _ _ (B + digit (t.matrix (i % t.width)) (j % t.width))
  rw [eq,triple_digit]
  · have me (x y z : Nat) : mac x y z = x * y + z := rfl
    simp only [Respects, Tables.valAt, encode, triple, me, Int.natCast_add, Int.natCast_mul]
    unfold B radix offset at *
    omega
  · intro k hk
    have hk' : k < t.width := by omega
    exact ⟨(centered_spec hx ex hk').2, (centered_spec hy ey hk').2, (centered_spec hz ez hk').2⟩

end Gram
