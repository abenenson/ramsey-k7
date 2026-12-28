import RamseySeven.Marked.Variance

/-! # Nonnegative mean of all six classes of products -/

noncomputable section
namespace RamseySeven.Mark
open Comparison.Flags

def oneBit (x : Bool) : Nat := if x then 1 else 0
def three (x y z : Bool) := (encode x y z).val

@[simp] theorem three_first (x y z : Bool) : first (three x y z) = oneBit x := by
  revert x y z; decide +kernel
@[simp] theorem three_second (x y z : Bool) : second (three x y z) = oneBit y := by
  revert x y z; decide +kernel
@[simp] theorem three_third (x y z : Bool) : third (three x y z) = oneBit z := by
  revert x y z; decide +kernel

variable {α : Type} (b : Graph α) (q : Member → α) (y z w : α)

def mask (v : α) (i : Member) := oneBit (b (q i) v)
def marks (i : Member) := encode (b (q i) y) (b (q i) z) (b (q i) w)
def edges := three (b y z) (b y w) (b z w)
def sample := extend (marks b q y z w)

@[simp] theorem sample_val (i : Member) :
    sample b q y z w i = three (b (q i) y) (b (q i) z) (b (q i) w) := extend_val _ _

theorem hit0 : hit (sample b q y z w) 0 = size (mask b q y) := by
  change stats _ first = _
  simp only [stats_sum,sample_val,three_first,size,mask]

theorem hit1 : hit (sample b q y z w) 1 = size (mask b q z) := by
  change stats _ second = _
  simp only [stats_sum,sample_val,three_second,size,mask]

theorem hit2 : hit (sample b q y z w) 2 = size (mask b q w) := by
  change stats _ third = _
  simp only [stats_sum,sample_val,three_third,size,mask]

theorem agree01 : agree (sample b q y z w) 0 1 = count (mask b q y) (mask b q z) := by
  change stats _ (fun a => first a * second a) = _
  simp only [stats_sum,sample_val,three_first,three_second,count,mask]

theorem agree02 : agree (sample b q y z w) 0 2 = count (mask b q y) (mask b q w) := by
  change stats _ (fun a => first a * third a) = _
  simp only [stats_sum,sample_val,three_first,three_third,count,mask]

theorem agree12 : agree (sample b q y z w) 1 2 = count (mask b q z) (mask b q w) := by
  change stats _ (fun a => second a * third a) = _
  simp only [stats_sum,sample_val,three_second,three_third,count,mask]

theorem overlap_eq : overlap (sample b q y z w) =
    intersect (mask b q y) (mask b q z) (mask b q w) := by
  change stats _ (fun a => first a * (second a * third a)) = _
  simp only [stats_sum,sample_val,three_first,three_second,three_third,intersect,mask]

theorem hit_bound (v : α) : size (mask b q v) ≤ 7 := by
  have h (i : Member) : mask b q v i ≤ 1 := by simp [mask,oneBit]; split <;> decide
  simpa [size] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem comp (u : Member → Nat) (hu : ∀ i, u i ≤ 1) (f : Member → Nat) :
    ∑ i, (1 - u i) * f i = Nat.sub (∑ i, f i) (∑ i, u i * f i) := by
  apply Nat.eq_sub_of_add_eq
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← add_mul,Nat.sub_add_cancel (hu i),one_mul]

variable [Fintype α]

private theorem all_scatter (x : α → Member → Nat) :
    Positive (fun v t => scatter 7 (count (x v) (x t)) (size (x v)) (size (x t))) := by
  simpa [count,size,intersect] using positive_scatter (fun _ => 1) x

private theorem rest_scatter (u : Member → Nat) (hu : ∀ i, u i ≤ 1)
    (x : α → Member → Nat) :
    Positive (fun v t => scatter (Nat.sub 7 (size u))
      (Nat.sub (count (x v) (x t)) (intersect u (x v) (x t)))
      (Nat.sub (size (x v)) (count u (x v))) (Nat.sub (size (x t)) (count u (x t)))) := by
  have h : size (fun i => 1 - u i) = Nat.sub 7 (size u) := by
    simpa [size] using comp u hu (fun _ => 1)
  have d := positive_scatter (fun i => 1 - u i) x
  rw [show size (fun i => 1 - u i) = _ from h] at d
  simpa only [count,size,intersect,comp u hu] using d

set_option maxHeartbeats 1000000 in
theorem squares_mean (t : Ticket) :
    Positive (fun z w => squares t (sample b q y z w) (edges b y z w)) := by
  let x := mask b q
  let j := size (x y)
  let k (v : α) := size (x v)
  let l (v : α) := Nat.add (Nat.mul 2 (k v)) (oneBit (b y v))
  let m (v : α) := col j (k v) (count (x y) (x v)) (oneBit (b y v))
  have hu (i) : x y i ≤ 1 := by simp [x,mask,oneBit]; split <;> decide
  have fixed := Positive.const (α := α) 420 (by decide)
  simp only [squares,hit0,hit1,hit2,agree01,agree02,agree12,overlap_eq,edges,three_first,three_second]
  exact (((((fixed.gram (t.factors 0) k).add
      ((all_scatter x).gram (t.factors 1) k)).add
      (fixed.gram (t.factors (2+j)) l)).add
      (fixed.gram (t.factors (10+j)) m)).add
      ((positive_scatter (x y) x).gram (t.factors (18+j)) m)).add
      ((rest_scatter (x y) hu x).gram (t.factors (26+j)) m)

end RamseySeven.Mark
