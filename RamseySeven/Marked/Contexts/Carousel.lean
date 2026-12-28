import RamseySeven.Marked.Contexts.Scene
import RamseySeven.OrderEight.Lookup.Planes

/-! # Weighted cancellation along isomorphisms

A permutation of the marked contexts need only preserve the probability
of an individual labelled outcome. Lower bounds by successive differences
then add to zero, regardless of how many cycles the proposal has.
-/

noncomputable section
namespace RamseySeven.Mark
open Comparison Comparison.Flags Comparison.Catalogue Comparison.Sampling Lookup Cover

abbrev Context := Fin 27456
abbrev labels : Ten ≃ Fin 10 := finSumFinEquiv
abbrev positions : Fin 3432 × Triple ≃ Context := finProdFinEquiv

def family (i : Context) := representative book (positions.symm i).1
def outside (i : Context) := (positions.symm i).2
def raw (i : Nat) := entry book (Nat.div i 8)

def digit (x i : Nat) := Nat.beq (field x 1 1 i) 1

theorem digit_spec (x i : Nat) : digit x i = x.testBit i := by
  rw [digit,field_one]
  cases x.testBit i <;> rfl

def wire (w e i j : Nat) : Bool :=
  if Nat.ble 7 i then
    if Nat.ble 7 j then digit e (Nat.sub (Nat.add (Nat.sub i 7) (Nat.sub j 7)) 1)
    else digit (field w 3 7 j) (Nat.sub i 7)
  else
    if Nat.ble 7 j then digit (field w 3 7 i) (Nat.sub j 7)
    else true

theorem wire_eq (w : Nat) (e : Triple) (x y : Ten) :
    wire w e (labels x) (labels y) = scene (row w) e x y := by
  have left (i : Member) : (labels (Sum.inl i)).val = i.val := rfl
  have right (i : Outer) : (labels (Sum.inr i)).val = 7 + i.val := rfl
  have low (i : Member) : ¬ 7 ≤ i.val := Nat.not_le_of_gt i.isLt
  rcases x with i|i <;> rcases y with j|j <;>
    simp [wire,left,right,Nat.ble_eq,low,digit_spec,row,scene,outerEdge,readBit]

def atEdge (i u v : Nat) := wire (raw i) (Nat.mod i 8) u v

theorem atEdge_eq (i : Context) (x y : Ten) :
    atEdge i (labels x) (labels y) = scene (family i) (outside i) x y :=
  wire_eq (raw i) (outside i) x y

theorem scene_symm (r : Pattern) (e : Triple) : Symmetric (scene r e) := by
  rintro (i|i) (j|j) <;> first | rfl | simp [scene,outerEdge,add_comm]

def vertex (w i : Nat) := Nat.mod (field (Nat.shiftRight w 30) 4 15 i) 10

def isoTest (i j w : Nat) :=
  every (fun y => every (fun x =>
    let a := vertex w x
    let b := vertex w y
    !(a == b) && (atEdge i x y == atEdge j a b)) y) 10

theorem isoTest_spec {i j : Context} {w : Nat} (h : isoTest i j w = true) :
    ∃ π : Equiv.Perm Ten, ∀ x y, x ≠ y →
       scene (family i) (outside i) x y = scene (family j) (outside j) (π x) (π y) := by
  let π := fun x : Ten => labels.symm ⟨vertex w (labels x),Nat.mod_lt _ (by decide)⟩
  have map (x : Ten) : (labels (π x)).val = vertex w (labels x) :=
    congrArg Fin.val (labels.apply_symm_apply _)
  have aux (x y : Ten) (lt : labels x < labels y) :
      π x ≠ π y ∧ scene (family i) (outside i) x y =
        scene (family j) (outside j) (π x) (π y) := by
    have ok := every_spec (every_spec h (labels y).isLt)
      (show (labels x).val < (labels y).val from lt)
    simp only [Bool.and_eq_true,Nat.not_beq_eq_true_eq,beq_iff_eq] at ok
    constructor
    · intro eq
      apply ok.1
      rw [← map,← map,eq]
    rw [← atEdge_eq,← atEdge_eq,map,map]
    exact ok.2
  have all (x y : Ten) (ne : x ≠ y) :
      π x ≠ π y ∧ scene (family i) (outside i) x y =
        scene (family j) (outside j) (π x) (π y) := by
    rcases lt_or_gt_of_ne (labels.injective.ne ne) with lt|lt
    · exact aux x y lt
    rw [scene_symm,scene_symm (family j)]
    exact ⟨(aux y x lt).1.symm,(aux y x lt).2⟩
  have inj : Function.Injective π := fun x y eq => by
    by_contra ne
    exact (all x y ne).1 eq
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),
    fun x y hxy => (all x y hxy).2⟩

def forward (c : Nat → Nat) (i : Nat) := Nat.mod (field (c i) 15 32767 0) 27456
def advance (c : Nat → Nat) (i : Context) : Context :=
  ⟨forward c i,Nat.mod_lt _ (by decide)⟩
def cycleTest (c : Nat → Nat) (i : Nat) :=
  let j := forward c i
  Nat.beq (field (c j) 15 32767 1) i && isoTest i j (c i)

theorem cycle_spec (c : Nat → Nat) (h : Span (cycleTest c) 0 27456) :
    Function.Bijective (advance c) ∧ ∀ i : Context, isoTest i (advance c i) (c i) = true := by
  have ok (i : Context) := h i (Nat.zero_le _) i.isLt
  simp only [cycleTest,Bool.and_eq_true,Nat.beq_eq] at ok
  refine ⟨Finite.injective_iff_bijective.mp ?_, fun i => (ok i).2⟩
  intro i j eq
  have focus : forward c i = forward c j := congrArg Fin.val eq
  apply Fin.ext
  exact (ok i).1.symm.trans ((congrArg (fun k => field (c k) 15 32767 1) focus).trans (ok j).1)

theorem cancel {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}
    (hp : Law p) (hb : Symmetric b) (U : Pattern → Triple → ℝ)
    (invU : ∀ r e (σ : Equiv.Perm Member), U (r ∘ σ) e = U r e)
    (c : Nat → Nat) (h : Span (cycleTest c) 0 27456)
    (A : Context → ℝ) (bound : ∀ i : Context, A (advance c i) - A i ≤
      (copies (family i) : ℝ) * U (family i) (outside i)) :
    0 ≤ observed p b U := by
  obtain ⟨bij,ok⟩ := cycle_spec c h
  let E := Equiv.ofBijective _ bij
  let P := fun i => probability p b (family i) (outside i)
  have same (i) : P i = P (E i) := by
    obtain ⟨π,H⟩ := isoTest_spec (i := i) (j := E i) (ok i)
    exact prob_iso _ _ π H
  rw [census p b hb U invU,← Fintype.sum_prod_type',← positions.symm.sum_comp]
  calc
    0 = ∑ i, (P (E i) * A (E i) - P i * A i) := by
      rw [Finset.sum_sub_distrib,E.sum_comp (fun i => P i * A i),sub_self]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      change _ ≤ (copies (family i) : ℝ) * (P i * U (family i) (outside i))
      rw [← same,← mul_sub,mul_left_comm (copies (family i) : ℝ)]
      exact mul_le_mul_of_nonneg_left (bound i) (prob_nonneg p b hp _ _)

end RamseySeven.Mark
