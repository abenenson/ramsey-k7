-- Modified from jamesal1/ramsey_proofs
-- at 1f1bdfb46169602c71b3578d67855ac70e975eb0 (Apache-2.0). See NOTICE.
-- c89d/lean/Cover89.lean
-- c89d/lean/Extensions.lean
-- c89d/lean/FastCover.lean
module
public import RamseySeven.Sampling.Flags
public import Mathlib.GroupTheory.Perm.Fin

/-! # A checked vertex-extension cover

Adapted from jamesal1, c89d/lean/Cover89.lean (Apache-2.0, see NOTICE).
A row packs one candidate relabelling per possible neighbourhood of the new
vertex. Only the strict upper triangle needs to be compared. The same loop
checks injectivity. The proof requires neither canonical labels nor uniqueness.
-/

@[expose] public section
namespace Comparison.Cover
open Flags

abbrev G (n : ℕ) := Graph (Fin n)
variable {n : ℕ}

/-- Bits below the diagonal are not stored. -/
def bit (g i : Nat) := !(Nat.beq (Nat.land 1 (Nat.shiftRight g i)) 0)

def index (i j : Nat) :=
  Nat.add (Nat.div (Nat.mul j (Nat.sub j 1)) 2) i

def edge (g i j : Nat) : Bool :=
  if Nat.ble i j then bit g (index i j) else bit g (index j i)

def graph (n g : ℕ) : G n := fun i j => i != j && edge g i j

def Simple (a : G n) : Prop := Catalogue.Symmetric a ∧ ∀ i, a i i = false

theorem edge_comm (g i j : Nat) : edge g i j = edge g j i := by
  unfold edge
  simp only [Nat.ble_eq]
  split_ifs <;> first | rfl | omega | rw [show i = j by omega]

theorem simple (n g : Nat) : Simple (graph n g) := by
  constructor
  · intro i j
    simp only [graph, edge_comm g i.val j.val, bne_comm (a := i)]
  · intro i
    simp [graph]

/-- Packed list of triangular masks. -/
structure Deck where
  size : Nat
  masks : Nat

def Deck.atIndex (r : Deck) (i : Nat) :=
  Nat.mod (Nat.shiftRight r.masks (Nat.mul i 28)) 268435456

/-- Every labelled simple graph is a pullback of a listed mask. -/
def Covers (n : Nat) (r : Deck) : Prop :=
  ∀ a : G n, Simple a → ∃ i < r.size, ∃ σ : Equiv.Perm (Fin n),
    a = pull (graph n (r.atIndex i)) σ

theorem zero : Covers 0 ⟨1,0⟩ := by
  intro a _
  refine ⟨0, by decide, Equiv.refl _, ?_⟩
  funext i
  exact Fin.elim0 i

def every (f : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i prev => f i && prev)

theorem every_spec {f : Nat → Bool} {m : Nat} (h : every f m = true)
    {i : Nat} (hi : i < m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (f m && every f m) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | rfl
    · exact ih h.2 l
    exact h.1

private theorem encode (v : Fin n → Bool) :
    ∃ x < 2^n, ∀ i : Fin n, bit x i = v i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,e⟩ := ih (fun i => v i.succ)
    let y := if v 0 then 1 else 0
    have hy : y < 2^1 := by unfold y; split <;> decide
    refine ⟨2^1*x + y, by rw [pow_succ]; omega, ?_⟩
    intro i
    change Nat.testBit (2^1*x+y) i = v i
    rw [Nat.testBit_two_pow_mul_add x hy]
    cases i using Fin.cases with
    | zero => cases h : v 0 <;> simp [y,h]
    | succ j =>
      simp only [Fin.val_succ,Nat.succ_sub_one]
      rw [ite_eq_right (by omega)]
      exact e j

def image (n k i : Nat) :=
  Nat.mod (Nat.mod (Nat.shiftRight k (Nat.mul 3 i)) 8) (Nat.add n 1)

def expected (g x i j : Nat) :=
  if Nat.beq i 0 then bit x (Nat.sub j 1)
  else bit g (index (Nat.sub i 1) (Nat.sub j 1))

def verify (n g x b k : Nat) :=
  every (fun j => every (fun i =>
    let u := image n k i
    let v := image n k j
    !(u == v) && (expected g x i j == edge b u v)) j) (n+1)

def addVertex (g : G n) (v : Fin n → Bool) : G (n+1) :=
  Fin.cases (Fin.cases false v) (fun i => Fin.cases (v i) (g i))

theorem add_simple {a : G n} (h : Simple a) (v : Fin n → Bool) :
    Simple (addVertex a v) := by
  constructor
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [addVertex]
    exact h.1 _ _
  · intro i
    cases i using Fin.cases <;> simp [addVertex,h.2]

theorem expected_eq {i j : Fin (n+1)} (h : i < j) (g x : Nat) :
    addVertex (graph n g) (fun t => bit x t) i j = expected g x i j := by
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (lt_irrefl _ h).elim
  · simp [addVertex,expected]
  · exact (Nat.not_lt_zero _ h).elim
  · rename_i i j
    have e := Fin.succ_lt_succ_iff.mp h
    have l : i.val ≤ j.val := e.le
    simp [addVertex,expected,graph,edge,Nat.ble_eq,l,ne_of_lt e]

theorem verified {g x b k : Nat} (h : verify n g x b k = true) :
    ∃ σ : Equiv.Perm (Fin (n+1)), addVertex (graph n g) (fun i => bit x i) =
      pull (graph (n+1) b) σ := by
  let f (i : Fin (n+1)) : Fin (n+1) := ⟨image n k i, Nat.mod_lt _ (Nat.succ_pos n)⟩
  have E (i j : Fin (n+1)) (l : i < j) :
      f i ≠ f j ∧ addVertex (graph n g) (fun t => bit x t) i j =
        graph (n+1) b (f i) (f j) := by
    have a := every_spec (every_spec h j.isLt) (show i.val < j.val from l)
    simp only [Bool.and_eq_true, Nat.not_beq_eq_true_eq, beq_iff_eq] at a
    have ne : f i ≠ f j := fun e => a.1 (congrArg Fin.val e)
    refine ⟨ne, ?_⟩
    rw [expected_eq l, graph, bne_iff_ne.mpr ne, Bool.true_and]
    exact a.2
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact ((E i j l).1 e).elim
    · exact l
    · exact ((E j i l).1 e.symm).elim
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  funext i j
  change _ = graph (n+1) b (f i) (f j)
  have a := add_simple (simple n g) (fun t => bit x t)
  rcases lt_trichotomy i j with l|rfl|l
  · exact (E i j l).2
  · rw [a.2, (simple _ _).2]
  rw [a.1, (simple _ _).1]
  exact (E j i l).2

/-- A witness packs an index above eight three-bit vertex images. -/
def entry (n g x : Nat) (r : Deck) (k : Nat) :=
  let j := Nat.shiftRight k 24
  Nat.ble (Nat.add j 1) r.size && verify n g x (r.atIndex j) k

def row (n g : Nat) (r : Deck) (hints : Nat) :=
  every (fun x => entry n g x r
    (Nat.mod (Nat.shiftRight hints (Nat.mul x 40)) 1099511627776)) (2^n)

def check (n : Nat) (a b : Deck) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun k _ ih i => row n (a.atIndex i) b k && ih (Nat.add i 1))

/-- The half-open interval of source masks whose extensions are covered. -/
def Range (n : Nat) (a b : Deck) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ v : Fin n → Bool, ∃ j < b.size,
    ∃ σ : Equiv.Perm (Fin (n+1)),
    addVertex (graph n (a.atIndex i)) v = pull (graph (n+1) (b.atIndex j)) σ

theorem fromCheck {a b : Deck} {lo hi : Nat} (ks : List Nat)
    (len : lo + ks.length = hi) (ok : check n a b ks lo = true) : Range n a b lo hi := by
  induction ks generalizing lo with
  | nil =>
    intro i hl hu
    simp at len
    omega
  | cons k ks ih =>
    change (row n (a.atIndex lo) b k && check n a b ks (lo+1)) = true at ok
    rw [Bool.and_eq_true] at ok
    intro i hl hu v
    rcases hl.eq_or_lt with rfl|lt
    · obtain ⟨x,hx,hv⟩ := encode v
      have h := every_spec ok.1 hx
      simp only [entry, Bool.and_eq_true, Nat.ble_eq] at h
      rw [← show (fun t : Fin n => bit x t) = v from funext hv]
      exact ⟨_,h.1,verified h.2⟩
    simp only [List.length_cons] at len
    exact ih (by omega) ok.2 i lt hu v

theorem Range.join {a b : Deck} {l m u : Nat} (p : Range n a b l m)
    (q : Range n a b m u) : Range n a b l u := by
  intro i hi hu
  rcases lt_or_ge i m with h|h
  · exact p i hi h
  exact q i h hu

theorem next {a b : Deck} (prior : Covers n a)
    (ok : Range n a b 0 a.size) : Covers (n+1) b := by
  intro c hc
  have hsub : Simple (pull c Fin.succ) := ⟨fun i j => hc.1 _ _,fun i => hc.2 _⟩
  obtain ⟨i,hi,σ,hσ⟩ := prior _ hsub
  let g := graph n (a.atIndex i)
  let v (j : Fin n) := c 0 (σ.symm j).succ
  let τ : Equiv.Perm (Fin (n+1)) := Equiv.Perm.decomposeFin.symm (0,σ)
  have e : c = pull (addVertex g v) τ := by
    funext j l
    cases j using Fin.cases <;> cases l using Fin.cases
    · simp [τ,pull,addVertex,hc.2]
    · simp [τ,pull,addVertex,v]
    · rw [hc.1]; simp [τ,pull,addVertex,v]
    · rename_i j l
      have eq := congrFun (congrFun hσ j) l
      simpa [τ,pull,addVertex,g] using eq
  obtain ⟨j,hj,π,hπ⟩ := ok i (Nat.zero_le _) hi v
  refine ⟨j,hj,τ.trans π,?_⟩
  rw [e]
  unfold g
  rw [hπ]
  rfl

end Comparison.Cover
