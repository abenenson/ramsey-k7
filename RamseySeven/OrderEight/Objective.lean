import RamseySeven.OrderEight.Cliques
import RamseySeven.OrderEight.Lookup.Geometry

/-! # Exchangeability and expectation of the clique objectives -/

noncomputable section
namespace RamseySeven.Lookup
open Comparison Flags Cover
open scoped Classical

structure Objective where
  sample : Sample
  masks : List Nat
  orders : Nat
  swaps : Nat

def Objective.order (o : Objective) := field o.orders 24 16777215
def Objective.swapIndex (o : Objective) (k i : Nat) :=
  field o.swaps 6 63 (Nat.add (Nat.mul o.masks.length k) i)

def inspectSet (o : Objective) (i : Nat) :=
  validSample o.sample (o.order i) (o.masks.getD i 0)

def inspectSwap (o : Objective) (k : Fin 7) (i : Nat) :=
  let j := o.swapIndex k i
  Nat.ble (Nat.add j 1) o.masks.length &&
    Nat.beq (o.swapIndex k j) i &&
    decide (∀ x : Fin 8,
      side o.sample (o.order i) x =
        side o.sample (o.order j) (Equiv.swap k.castSucc k.succ x))

structure Ready (o : Objective) : Prop where
  samples : ∀ i < o.masks.length, inspectSet o i = true
  switches : ∀ k : Fin 7, ∀ i < o.masks.length, inspectSwap o k i = true

theorem complete_congr {s t : Fin 8 → Bool} {e : Equiv.Perm (Fin 8)}
    (h : ∀ x, s x = t (e x)) (a : G 8) :
    complete s (pull a e) ↔ complete t a := by
  constructor
  · intro H i j ne hi hj
    simpa [pull] using H (e.symm i) (e.symm j) (fun eq => ne (e.symm.injective eq))
      (by rw [h,e.apply_symm_apply,hi]) (by rw [h,e.apply_symm_apply,hj])
  intro H i j ne hi hj
  exact H _ _ (fun eq => ne (e.injective eq)) ((h i).symm.trans hi) ((h j).symm.trans hj)

def objective (ms : List Nat) (a : G 8) : ℝ := monoCount (code a) ms

theorem Ready.invariant {o : Objective} (h : Ready o) : Adjacent (objective o.masks) := by
  intro k a ha
  let e := Equiv.swap k.castSucc k.succ
  have s (i : Nat) (hi : i < o.masks.length) := h.switches k i hi
  simp only [inspectSwap,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq] at s
  have mem (i : Nat) (hi : i ∈ Finset.range o.masks.length) :
      o.swapIndex k i ∈ Finset.range o.masks.length :=
    Finset.mem_range.mpr (s i (Finset.mem_range.mp hi)).1.1
  have inv (i : Nat) (hi : i ∈ Finset.range o.masks.length) :
      o.swapIndex k (o.swapIndex k i) = i := (s i (Finset.mem_range.mp hi)).1.2
  rw [objective,objective,mono_sum,mono_sum]
  apply Finset.sum_nbij' (o.swapIndex k) (o.swapIndex k) mem mem inv inv
  intro i hi
  have p := h.samples i (Finset.mem_range.mp hi)
  have q := h.samples _ (Finset.mem_range.mp (mem i hi))
  simp only [inspectSet,validSample,Bool.and_eq_true] at p q
  have he : Catalogue.Symmetric (pull a e) := fun x y => ha.1 (e x) (e y)
  rw [hit_eq p.2 he,hit_eq q.2 ha.1,complete_congr (s i (Finset.mem_range.mp hi)).2]

theorem Ready.score {o : Objective} (h : Ready o)
    {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α} (hp : Law p)
    (hb : Catalogue.Symmetric b) :
    draw p (fun v => objective o.masks (pull b v)) =
      o.masks.length * K (Catalogue.bit b) p o.sample.k := by
  simp only [objective,mono_sum,draw,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ Finset.range o.masks.length, K (Catalogue.bit b) p o.sample.k :=
      Finset.sum_congr rfl fun i hi => sample_score hp hb (h.samples i (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end RamseySeven.Lookup
