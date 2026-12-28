import RamseySeven.Marked.Contexts.Carousel

/-! # Integer scores in the marked experiment

All scalars have a common scale. A factor entry carries scale ten million.
The remaining factor 420 allows centring on any nonempty subset of members.
Summation over the 42 ordered choices removes the partner denominator.
-/

noncomputable section
namespace RamseySeven.Mark
open Lookup

structure Ticket where
  b : Nat → Int
  delta : Nat → Int
  factors : Nat → List Nat
  pair : Nat → Nat → Int

def pick (x i : Nat) := field x 1 1 i
def first (x : Nat) := pick x 0
def second (x : Nat) := pick x 1
def third (x : Nat) := pick x 2

def cubic (B : Nat → Int) (a b : Nat) : Int :=
  let i : Int := first a
  let u : Int := second a
  let v : Int := third a
  let r := 1 - (first b : Int)
  let s := 1 - (second b : Int)
  let t := 1 - (third b : Int)
  B 144 + B 145*i + B 146*i*r + B 147*i*u + B 148*i*r*u + B 149*i*r*u*s +
    i*u*v*(B 151 + B 152*r + B 153*r*s + B 154*r*s*t)

def slot (j i : Nat) := Nat.sub (Nat.sub (Nat.add (Nat.mul 2 j) i) 1)
  (if Nat.beq j 7 then 1 else 0)

def transition (B : Nat → Int) (j i a b : Nat) : Int :=
  if Nat.ble a b then
    B (Nat.add (Nat.mul 10 (slot j i))
      (Nat.add (Nat.sub (Nat.mul 3 a) (Nat.div (Nat.mul a (Nat.sub a 1)) 2)) b))
  else 0

def incident (t : Ticket) (j e a : Nat) :=
  transition t.b j (first a) (Nat.add (second a) (Nat.mul 2 (first e)))
    (Nat.add (third a) (Nat.mul 2 (second e))) -
      t.delta (Nat.add a (Nat.mul 8 e))

def charge (B : Nat → Int) (j k e : Nat) : Int :=
  if Nat.beq j 0 && Nat.beq k 0 && Nat.beq (first e) 0 then
    B 175 + (B 176 - B 175) * (1 - (second e : Int)) * (1 - (third e : Int)) +
      B 150 * (1 - (second e : Int))
  else 0

def signed (x i : Nat) := Int.subNatNat (field x 32 4294967295 i) 2147483648

def kernel (xs : List Nat) (i j : Nat) : Int :=
  List.rec (motive := fun _ => Int) 0
    (fun x _ v => signed x i * signed x j + v) xs

def stats (r : Nat → Nat) (f : Nat → Nat) := over (fun i => f (r i)) 7

def hit (r : Nat → Nat) (i : Nat) := stats r (fun a => pick a i)
def agree (r : Nat → Nat) (i j : Nat) :=
  stats r (fun a => Nat.mul (pick a i) (pick a j))
def overlap (r : Nat → Nat) := stats r (fun a => Nat.mul (first a) (Nat.mul (second a) (third a)))

def col (j k a e : Nat) :=
  Nat.add (Nat.mul 2 (Nat.add (Nat.mul (Nat.sub 8 j) a) (Nat.sub k a))) e

def scatter (m n r s : Nat) : Int :=
  (Nat.div 420 m : Nat) * Int.subNatNat (Nat.mul m n) (Nat.mul r s)

def squares (t : Ticket) (r : Nat → Nat) (e : Nat) :=
  let j := hit r 0
  let k := hit r 1
  let l := hit r 2
  let n := agree r 1 2
  let a := agree r 0 1
  let b := agree r 0 2
  let u := overlap r
  let p := col j k a (first e)
  let q := col j l b (second e)
  let dot := fun x => kernel (t.factors x)
  420 * dot 0 k l + scatter 7 n k l * dot 1 k l +
    420 * dot (Nat.add 2 j) (Nat.add (Nat.mul 2 k) (first e)) (Nat.add (Nat.mul 2 l) (second e)) +
    420 * dot (Nat.add 10 j) p q + scatter j u a b * dot (Nat.add 18 j) p q +
    scatter (Nat.sub 7 j) (Nat.sub n u) (Nat.sub k a) (Nat.sub l b) * dot (Nat.add 26 j) p q

def seven (f : Nat → Int) : Int :=
  Nat.rec (motive := fun _ => Int) 0 (fun i v => f i + v) 7

def perMember (r : Nat → Nat) (g : Nat → Int) := seven (fun i => g (r i))

def partners (r : Nat → Nat) (g : Nat → Nat → Int) :=
  seven (fun i => seven (fun j => if Nat.beq i j then 0 else g (r i) (r j)))

def total (t : Ticket) (r : Nat → Nat) (e : Nat) :=
  6 * perMember r (incident t (hit r 0) e) - partners r t.pair -
    42 * (charge t.b (hit r 0) (hit r 1) e + squares t r e + t.b 236)

def result (t : Ticket) (i : Nat) :=
  let w := raw i
  (frequency w : Int) * total t (field w 3 7) (Nat.mod i 8)

def testScore (c : Nat → Nat) (t : Ticket) (A : Nat → Int) (i : Nat) :=
  decide (A (forward c i) - A i ≤ result t i)

end RamseySeven.Mark
