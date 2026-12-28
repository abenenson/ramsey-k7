import RamseySeven.Comparison.Quartic.Bisect

/-! # Cover of the nonnegative orthant by certified bisections -/

noncomputable section
namespace RamseySeven.Tetra

inductive Edge where
  | e01
  | e02
  | e03
  | e12
  | e13
  | e23

def left (e : Edge) : Net → Net :=
  match e with
  | .e01 => sub01
  | .e02 => sub02
  | .e03 => sub03
  | .e12 => sub12
  | .e13 => sub13
  | .e23 => sub23

def right (e : Edge) : Net → Net :=
  match e with
  | .e01 => sub10
  | .e02 => sub20
  | .e03 => sub30
  | .e12 => sub21
  | .e13 => sub31
  | .e23 => sub32

theorem halves (q : Net) (e : Edge) (l : Good (left e q)) (r : Good (right e q)) : Good q := by
  intro a b c d ha hb hc hd
  cases e with
  | e01 =>
    rcases le_total a b with h|h
    · have z := l a ((b-a)/2) (c/2) (d/2) ha (by linarith) (by positivity) (by positivity)
      rw [left,val_sub01] at z
      convert z using 2 <;> ring
    · have z := r ((a-b)/2) b (c/2) (d/2) (by linarith) hb (by positivity) (by positivity)
      rw [right,val_sub10] at z
      convert z using 2 <;> ring
  | e02 =>
    rcases le_total a c with h|h
    · have z := l a (b/2) ((c-a)/2) (d/2) ha (by positivity) (by linarith) (by positivity)
      rw [left,val_sub02] at z
      convert z using 2 <;> ring
    · have z := r ((a-c)/2) (b/2) c (d/2) (by linarith) (by positivity) hc (by positivity)
      rw [right,val_sub20] at z
      convert z using 2 <;> ring
  | e03 =>
    rcases le_total a d with h|h
    · have z := l a (b/2) (c/2) ((d-a)/2) ha (by positivity) (by positivity) (by linarith)
      rw [left,val_sub03] at z
      convert z using 2 <;> ring
    · have z := r ((a-d)/2) (b/2) (c/2) d (by linarith) (by positivity) (by positivity) hd
      rw [right,val_sub30] at z
      convert z using 2 <;> ring
  | e12 =>
    rcases le_total b c with h|h
    · have z := l (a/2) b ((c-b)/2) (d/2) (by positivity) hb (by linarith) (by positivity)
      rw [left,val_sub12] at z
      convert z using 2 <;> ring
    · have z := r (a/2) ((b-c)/2) c (d/2) (by positivity) (by linarith) hc (by positivity)
      rw [right,val_sub21] at z
      convert z using 2 <;> ring
  | e13 =>
    rcases le_total b d with h|h
    · have z := l (a/2) b (c/2) ((d-b)/2) (by positivity) hb (by positivity) (by linarith)
      rw [left,val_sub13] at z
      convert z using 2 <;> ring
    · have z := r (a/2) ((b-d)/2) (c/2) d (by positivity) (by linarith) (by positivity) hd
      rw [right,val_sub31] at z
      convert z using 2 <;> ring
  | e23 =>
    rcases le_total c d with h|h
    · have z := l (a/2) (b/2) c ((d-c)/2) (by positivity) (by positivity) hc (by linarith)
      rw [left,val_sub23] at z
      convert z using 2 <;> ring
    · have z := r (a/2) (b/2) ((c-d)/2) d (by positivity) (by positivity) (by linarith) hd
      rw [right,val_sub32] at z
      convert z using 2 <;> ring

inductive Plan where
  | leaf
  | fork (e : Edge) (l r : Plan)

def check (p : Plan) : Net → Bool :=
  Plan.rec (motive := fun _ => Net → Bool) leaf
    (fun e _ _ f g q => f (left e q) && g (right e q)) p

theorem sound {p : Plan} {q : Net} (ok : check p q = true) : Good q := by
  induction p generalizing q with
  | leaf => exact leaf_good q ok
  | fork e l r hl hr =>
    change (check l (left e q) && check r (right e q)) = true at ok
    exact halves q e (hl (Bool.and_eq_true_iff.mp ok).1) (hr (Bool.and_eq_true_iff.mp ok).2)

def pick (k : Nat) : Edge :=
  if Nat.beq k 1 then .e01 else
  if Nat.beq k 2 then .e02 else
  if Nat.beq k 3 then .e03 else
  if Nat.beq k 4 then .e12 else
  if Nat.beq k 5 then .e13 else .e23

/-- A missing instruction or exhausted depth requires the leaf test. -/
def decode (p : Nat) : Nat → Nat → Plan :=
  Nat.rec (motive := fun _ => Nat → Plan) (fun _ => .leaf) fun _ f i =>
    let code := Nat.land 65535 (Nat.shiftRight p (Nat.mul 16 i))
    if Nat.beq code 0 then .leaf else
      .fork (pick (Nat.land 7 code)) (f (Nat.add i 1)) (f (Nat.shiftRight code 3))

def verify (p : Nat) (q : Net) := check (decode p 74 0) q

theorem verified {p : Nat} {q : Net} (ok : verify p q = true) : Good q := sound ok

end RamseySeven.Tetra
