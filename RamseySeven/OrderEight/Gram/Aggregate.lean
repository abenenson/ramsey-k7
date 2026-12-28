import RamseySeven.OrderEight.Gram.Tables

/-! # Adding and reading simultaneous Gram evaluations -/

noncomputable section
namespace Gram

set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

/-- At most `limit` terms in the sum, with no carry yet assumed. -/
def Packed (x : Nat) (a b c : Int) (limit : Nat) : Prop :=
  ∃ n : Nat, n ≤ limit ∧
    (x : Int) = encode a b c n ∧
    (-offset * n ≤ a ∧ a ≤ (offset : Int) * 3 * n) ∧
    (-offset * n ≤ b ∧ b ≤ (offset : Int) * 3 * n) ∧
    (-offset * n ≤ c ∧ c ≤ (offset : Int) * 3 * n)

namespace Packed

variable {x y l m : Nat} {a b c d e f : Int}

theorem one (h : Respects a b c x) : Packed x a b c 1 := by
  refine ⟨1, Nat.le_refl _, ?_⟩
  simpa only [Respects, Int.natCast_one, Int.mul_one] using h

theorem zero (l : Nat) : Packed 0 0 0 0 l := by
  refine ⟨0, Nat.zero_le _, ?_⟩
  simp [encode]

theorem mono (h : Packed x a b c l) (le : l ≤ m) : Packed x a b c m := by
  obtain ⟨n,hn,h⟩ := h
  exact ⟨n,Nat.le_trans hn le,h⟩

theorem add (h : Packed x a b c l) (g : Packed y d e f m) :
    Packed (x+y) (a+d) (b+e) (c+f) (l+m) := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨k,hk,g⟩ := g
  refine ⟨n+k, Nat.add_le_add hn hk, ?_⟩
  unfold encode offset radix at *
  omega

theorem scale (h : Packed x a b c l) (k : Nat) :
    Packed (k*x) (k*a) (k*b) (k*c) (k*l) := by
  induction k with
  | zero => simpa using zero 0
  | succ k ih =>
    simp only [Nat.succ_mul, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    exact ih.add h

end Packed

def readLane (x i : Nat) :=
  ((Nat.mod (Nat.shiftRight x (Nat.mul 128 i)) radix : Nat) : Int) -
    (Nat.shiftLeft (Nat.shiftRight x 384) 96 : Nat)

theorem Packed.read {x l : Nat} {a b c : Int} (h : Packed x a b c l)
    (small : l < 2^30) : readLane x 0 = a ∧ readLane x 1 = b ∧ readLane x 2 = c := by
  obtain ⟨n,hn,h⟩ := h
  change (↑((x >>> 0) % radix) - ↑((x >>> 384) <<< 96) = a) ∧
    (↑((x >>> 128) % radix) - ↑((x >>> 384) <<< 96) = b) ∧
    (↑((x >>> 256) % radix) - ↑((x >>> 384) <<< 96) = c)
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  have step (v : Nat) (u q : Int) (hv : (v : Int) = u + radix * q)
      (hu : 0 ≤ u) (hl : u < radix) :
      ((v % radix : Nat) : Int) = u ∧ ((v / radix : Nat) : Int) = q := by
    have hq : 0 ≤ q := by unfold radix at *; omega
    have e : v = u.toNat + radix * q.toNat := by unfold radix at *; omega
    rw [e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (show 0 < radix by decide),
      Nat.mod_eq_of_lt (show u.toNat < radix by omega),Nat.div_eq_of_lt (show u.toNat < radix by omega)]
    omega
  obtain ⟨hx,ha,hb,hc⟩ := h
  unfold encode at hx
  have bd (u : Int) (hu : -offset * n ≤ u ∧ u ≤ (offset : Int) * 3 * n) :
      0 ≤ u + offset * n ∧ u + offset * n < radix := by
    unfold offset radix at *
    omega
  obtain ⟨a₀,a₁⟩ := step _ _ _ hx (bd _ ha).1 (bd _ ha).2
  obtain ⟨b₀,b₁⟩ := step _ _ _ a₁ (bd _ hb).1 (bd _ hb).2
  obtain ⟨c₀,c₁⟩ := step _ _ _ b₁ (bd _ hc).1 (bd _ hc).2
  rw [show x / 2^384 = x / radix / radix / radix by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl,
      show x / 2^256 = x / radix / radix by rw [Nat.div_div_eq_div_mul]; rfl,
      show x / 2^128 = x / radix by rfl, Nat.pow_zero, Nat.div_one]
  simp only [Int.natCast_mul,c₁,a₀,b₀,c₀]
  unfold offset
  omega

end Gram
