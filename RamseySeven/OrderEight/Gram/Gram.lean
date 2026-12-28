import RamseySeven.OrderEight.Gram.Packed

/-! # Signed Gram matrices and weighted evaluation of selected entries -/

noncomputable section
open Batch
namespace Gram

def bias : Int := 8796093022208
def coeff (x i : Nat) : Int := (digit x i : Int) - bias
def exactDot (xs : List Nat) (i j : Nat) : Int :=
  (xs.map (fun x => coeff x i * coeff x j)).sum

def center (ij si sj k : Nat) : Int :=
  (ij : Int) - bias * si - bias * sj + (k : Int) * (bias * bias)

def row (xs : List Nat) (i : Nat) := dot (fun x => digit x i) xs
def sums (xs : List Nat) := dot (fun _ => 1) xs

theorem decode {xs : List Nat} {w : Nat} (ok : Cells w xs = true) (i j : Nat) :
    center (digit (row xs i) j) (digit (sums xs) i) (digit (sums xs) j) xs.length =
      exactDot xs i j := by
  have h : ∀ x ∈ xs, digit x i < 2^44 := by
    simp only [Cells, Bool.and_eq_true, List.all_eq_true] at ok
    exact fun x hx => clean_bound (ok.2 x hx) _
  unfold row sums
  rw [(dot_ok ok _ h j).1, (dot_ok ok (fun _ => 1) (by intros; decide) i).1,
      (dot_ok ok (fun _ => 1) (by intros; decide) j).1]
  clear h ok
  unfold center exactDot coeff
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.add_mul, Int.mul_add, Int.one_mul,
      Int.sub_mul, Int.mul_sub] at ih ⊢
    rw [Int.mul_comm (digit x j : Int) (digit x i : Int), Int.mul_comm (digit x i : Int) bias]
    omega

def matchesAt (xs : List Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih i => Nat.beq (row xs i) x && ih (Nat.add i 1))

def good (w : Nat) (xs ys : List Nat) :=
  Cells w xs && Nat.beq ys.length w && matchesAt xs ys 0

def read (xs ys : List Nat) (i j : Nat) :=
  center (digit (ys.getD i 0) j) (digit (sums xs) i) (digit (sums xs) j) xs.length

def Correct (w : Nat) (xs ys : List Nat) : Prop :=
  Cells w xs = true ∧ ys.length = w ∧ ∀ i < w, ∀ j < w, read xs ys i j = exactDot xs i j

private theorem getRow (xs ys : List Nat) (p : Nat) (h : matchesAt xs ys p = true)
    (i : Nat) (hi : i < ys.length) : ys.getD i 0 = row xs (p+i) := by
  induction ys generalizing i p with
  | nil => simp at hi
  | cons y ys ih =>
    change (Nat.beq (row xs p) y && matchesAt xs ys (p+1)) = true at h
    simp only [Bool.and_eq_true,Nat.beq_eq] at h
    cases i with
    | zero => exact h.1.symm
    | succ i =>
      rw [show p + (i+1) = p+1+i by omega]
      exact ih _ h.2 _ (by simpa using hi)

theorem sound (w : Nat) (xs ys : List Nat) (ok : good w xs ys = true) :
    Correct w xs ys := by
  simp only [good,Bool.and_eq_true,Nat.beq_eq] at ok
  refine ⟨ok.1.1, ok.1.2, fun i hi j _ => ?_⟩
  rw [read, getRow xs ys 0 ok.2 i (by omega), Nat.zero_add]
  exact decode ok.1.1 i j

abbrev Site := Nat × Nat × Nat

def contract (g : Nat → Nat → Int) (l : List Site) :=
  List.rec (motive := fun _ => Int) 0
    (fun e _ z => (e.2.2 : Int) * g e.1 e.2.1 + z) l

def evalSite (xs : List Nat) (i j : Nat) :=
  center (digit (row xs i) j) (digit (sums xs) i) (digit (sums xs) j) xs.length

theorem contract_eq (xs : List Nat) (w : Nat) (h : Cells w xs = true) (l : List Site) :
    contract (evalSite xs) l = contract (exactDot xs) l := by
  rw [show evalSite xs = exactDot xs from funext fun i => funext fun j => decode h i j]

def valid (w : Nat) (l : List Site) := l.all (fun e => Nat.ble (e.1+1) w && Nat.ble (e.2.1+1) w)

structure Part where
  width : Nat
  factors : List Nat
  sites : List Site

def check (ps : List Part) :=
  ps.all (fun p => Cells p.width p.factors && valid p.width p.sites)

def value (f : List Nat → Nat → Nat → Int) (ps : List Part) :=
  (ps.map (fun p => contract (f p.factors) p.sites)).sum

def residual (obj floor : Int) (ps : List Part) :=
  check ps && decide (floor ≤ obj - value evalSite ps)

theorem residual_sound (obj floor : Int) (ps : List Part) (h : residual obj floor ps = true) :
    check ps = true ∧ floor ≤ obj - value exactDot ps := by
  simp only [residual, Bool.and_eq_true, decide_eq_true_eq] at h
  have eq : value evalSite ps = value exactDot ps := by
    unfold value
    congr 1
    apply List.map_congr_left
    intro p hp
    have good := (List.all_eq_true.mp h.1) p hp
    exact contract_eq _ p.width ((Bool.and_eq_true _ _).mp good).1 _
  exact ⟨h.1,eq ▸ h.2⟩

end Gram
