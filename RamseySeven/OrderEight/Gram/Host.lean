import RamseySeven.OrderEight.Gram.Gram

/-! # Evaluate signed Gram sums using two nonnegative accumulators -/

noncomputable section
namespace Gram
open Batch
def canon (f : Nat → Nat) (x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i _ => f i) (Nat.add x 1)
def plus (xs : List Nat) (i j : Nat) :=
  Nat.add (digit (canon (row xs) i) j) (Nat.shiftLeft xs.length 86)
def minus (xs : List Nat) (i j : Nat) :=
  Nat.shiftLeft (Nat.add (digit (sums xs) i) (digit (sums xs) j)) 43
def tally (f : Nat → Nat → Nat) : List Site → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun e _ z => mac (f e.1 e.2.1) e.2.2 z)
def cheap (p : Part) : Int :=
  (tally (plus p.factors) p.sites : Int) - tally (minus p.factors) p.sites

theorem cheap_eq (p : Part) : cheap p = contract (evalSite p.factors) p.sites := by
  obtain ⟨w,xs,l⟩ := p
  change (tally (plus xs) l : Int) - tally (minus xs) l = contract (evalSite xs) l
  induction l with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨i,j,m⟩ := s
    change ((plus xs i j * m + tally (plus xs) l : Nat) : Int) -
      ((minus xs i j * m + tally (minus xs) l : Nat) : Int) =
      (m : Int) * evalSite xs i j + contract (evalSite xs) l
    have eq : (plus xs i j : Int) - minus xs i j = evalSite xs i j := by
      change (((digit (row xs i) j + (xs.length <<< 86) : Nat) : Int) -
        (((digit (sums xs) i + digit (sums xs) j) <<< 43 : Nat) : Int)) = _
      simp only [Nat.shiftLeft_eq, Int.natCast_add,Int.natCast_mul,evalSite,center,bias]
      rw [Int.add_mul, Int.mul_comm (digit (sums xs) i : Int), Int.mul_comm (digit (sums xs) j : Int)]
      omega
    rw [← eq, Int.mul_sub, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
      Int.mul_comm (plus xs i j : Int), Int.mul_comm (minus xs i j : Int)]
    omega

def fast (obj floor : Int) (ps : List Part) :=
  check ps && decide (floor ≤ obj - (ps.map cheap).sum)
theorem fast_sound (obj floor : Int) (ps : List Part) (h : fast obj floor ps = true) :
    check ps = true ∧ floor ≤ obj - value exactDot ps := by
  apply residual_sound
  have e : cheap = fun p => contract (evalSite p.factors) p.sites := funext cheap_eq
  simp only [fast,e,residual,value,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,decide_eq_true h.2⟩
end Gram
