import RamseySeven.OrderEight.Lookup.Evaluate
import RamseySeven.OrderEight.Coverage.Cover

/-! # A basis check for simultaneous edge projections

Extraction and projection commute with bitwise union. To identify a proposed
bit plane it therefore suffices to test each of the 28 singleton masks.
-/

noncomputable section
namespace RamseySeven.Lookup
open Comparison.Cover

theorem field_one (g i : Nat) : field g 1 1 i = if g.testBit i then 1 else 0 := by
  change 1 &&& (g >>> (i * 1)) = _
  rw [Nat.mul_one, Nat.and_comm, show 1 = 2^1 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.pow_one, decide_eq_true_eq]
  split <;> omega

theorem field_or (x y w m i : Nat) :
    field (x ||| y) w m i = field x w m i ||| field y w m i := by
  change m &&& ((x ||| y) >>> (i*w)) = _
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_left]
  rfl

theorem gather_zero (p n : Nat) : gather 0 p n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change gather 0 p n ||| field 0 1 1 (field p 5 31 n) <<< n = _
    simp [ih,field_one]

theorem gather_or (x y p n : Nat) : gather (x ||| y) p n = gather x p n ||| gather y p n := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    let b := field p 5 31 n
    change gather (x ||| y) p n ||| field (x ||| y) 1 1 b <<< n =
      (gather x p n ||| field x 1 1 b <<< n) ||| (gather y p n ||| field y 1 1 b <<< n)
    rw [ih,field_or,Nat.shiftLeft_or_distrib]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or]
    ac_rfl

private theorem decompose (g n : Nat) :
    g % 2^(n+1) = g % 2^n ||| if g.testBit n then 2^n else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_trichotomy i n with h | rfl | h
  · split <;> simp [Nat.testBit_mod_two_pow, h, Nat.lt_succ_of_lt h, Nat.ne_of_gt h]
  · split <;> simp_all [Nat.testBit_mod_two_pow]
  · have a : ¬ i < n+1 := by omega
    split <;> simp [Nat.testBit_mod_two_pow, a, Nat.not_lt_of_ge h.le, Nat.ne_of_lt h]

theorem linear {p : Nat → Nat} {u : Nat → Nat} {b n : Nat}
    (z : u 0 = 0) (o : ∀ x y, u (x ||| y) = u x ||| u y)
    (e : ∀ i < 28, u (p i) = gather (2^i) b n)
    {g : Nat} (hg : g < 2^28) :
    u (scatter g p 28) = gather g b n := by
  suffices h : ∀ k ≤ 28, u (scatter g p k) = gather (g % 2^k) b n by
    simpa only [Nat.mod_eq_of_lt hg] using h 28 (by decide)
  intro k hk
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_one,gather_zero]
    exact z
  | succ k ih =>
    change u (scatter g p k ||| p k * field g 1 1 k) = _
    rw [o, ih (by omega), field_one, decompose, gather_or]
    split
    · rw [Nat.mul_one, e k hk]
    · rw [Nat.mul_zero, z, gather_zero]

def plane (i x : Nat) := field x 64 0xffffffffffffffff i
def fstBits (x : Nat) := Nat.land x 511
def sndBits (x : Nat) := Nat.land (Nat.shiftRight x 9) 511
def topBits (x : Nat) := Nat.shiftRight x 18

def basis (p : Plan) (s : Split) (i : Nat) :=
  every (fun k =>
    let v := plane i (p.planes k)
    let g := Nat.shiftLeft 1 k
    Nat.beq (topBits v) (gather g s.root p.layout.roots) &&
    Nat.beq (fstBits v) (gather g s.left p.layout.bits) &&
    Nat.beq (sndBits v) (gather g s.right p.layout.bits)) 28

theorem basis_spec {p : Plan} {s : Split} {i g : Nat} (h : basis p s i = true) (hg : g < 2^28) :
    topBits (proj g p i) = gather g s.root p.layout.roots ∧
    fstBits (proj g p i) = gather g s.left p.layout.bits ∧
    sndBits (proj g p i) = gather g s.right p.layout.bits := by
  have e (k : Nat) (hk : k < 28) := every_spec h hk
  simp only [Bool.and_eq_true,Nat.beq_eq] at e
  have f (k : Nat) : Nat.shiftLeft 1 k = 2^k := by
    change 1 <<< k = _
    rw [Nat.shiftLeft_eq,Nat.one_mul]
  simp only [f] at e
  have z : field 0 64 0xffffffffffffffff i = 0 := by
    change 0xffffffffffffffff &&& ((0 : Nat) >>> (i*64)) = 0
    simp
  refine ⟨linear (u := fun x => topBits (plane i x)) (p := p.planes) ?_ ?_
    (fun k hk => (e k hk).1.1) hg,
    linear (u := fun x => fstBits (plane i x)) (p := p.planes) ?_ ?_
    (fun k hk => (e k hk).1.2) hg,
    linear (u := fun x => sndBits (plane i x)) (p := p.planes) ?_ ?_
    (fun k hk => (e k hk).2) hg⟩
  · change field 0 64 _ i >>> 18 = _
    simp [z]
  · intro x y
    change field (x ||| y) 64 _ i >>> 18 = _
    rw [field_or, Nat.shiftRight_or_distrib]
    rfl
  · change field 0 64 _ i &&& 511 = _
    simp [z]
  · intro x y
    change field (x ||| y) 64 _ i &&& 511 = _
    rw [field_or,Nat.and_or_distrib_right]
    rfl
  · change (field 0 64 _ i >>> 9) &&& 511 = _
    simp [z]
  · intro x y
    change (field (x ||| y) 64 _ i >>> 9) &&& 511 = _
    rw [field_or,Nat.shiftRight_or_distrib,Nat.and_or_distrib_right]
    rfl

end RamseySeven.Lookup
