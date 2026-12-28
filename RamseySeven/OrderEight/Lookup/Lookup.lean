import RamseySeven.OrderEight.Gram.Host

/-! # Flag lookup and evaluation on packed labelled hosts

Each projection specifies the source edge for each bit of a root and two
extensions. A table selects the block and the list of column maps for a
given root. Both extensions use the same map in every product.
-/

noncomputable section
namespace RamseySeven.Lookup
open Gram

def field (x width mask i : Nat) :=
  Nat.land mask (Nat.shiftRight x (Nat.mul i width))

def gather (g p : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 fun i x =>
    Nat.lor x (Nat.shiftLeft (field g 1 1 (field p 5 31 i)) i)

structure Split where
  root : Nat
  left : Nat
  right : Nat

structure Layout where
  roots : Nat
  bits : Nat
  splits : List Split
  header : Nat
  offsets : Nat
  maps : Nat

def descriptor (l : Layout) (g : Nat) (s : Split) :=
  field l.header 40 0xffffffffff (gather g s.root l.roots)

def count (d : Nat) := Nat.land 1023 d
def block (d : Nat) := Nat.land 255 (Nat.shiftRight d 10)
def start (d : Nat) := Nat.shiftRight d 18

def subst (l : Layout) (i : Nat) :=
  let id := canon (field l.offsets 10 1023) i
  canon (fun j =>
    Nat.mod (Nat.shiftRight l.maps (Nat.shiftLeft (Nat.mul 9 j) l.bits))
      (Nat.shiftLeft 1 (Nat.shiftLeft 9 l.bits))) id

def remap (x a : Nat) := field x 9 511 a

def over (f : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 fun i x => Nat.add (f i) x

def entries (l : Layout) (s : Split) (g : Nat) (f : Nat → Nat → Nat → Nat) :=
  let d := descriptor l g s
  let a := gather g s.left l.bits
  let b := gather g s.right l.bits
  over (fun i =>
    let x := subst l (Nat.add i (start d))
    f (block d) (remap x a) (remap x b)) (count d)

def total (l : Layout) (g : Nat) (f : Nat → Nat → Nat → Nat) :=
  List.rec (motive := fun _ => Nat) 0
    (fun s _ u => Nat.add (entries l s g f) u) l.splits

def amount (l : Layout) (g : Nat) (xs : Nat → List Nat) :=
  (total l g (fun b => plus (xs b)) : Int) - total l g (fun b => minus (xs b))

end RamseySeven.Lookup
