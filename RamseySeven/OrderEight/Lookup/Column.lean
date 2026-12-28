import RamseySeven.OrderEight.Lookup.Planes
import RamseySeven.OrderEight.Lookup.Amount

/-! # Decoding the weighted sums

The semantic sum uses exact signed scalar products. Its nonnegativity
under independent sampling holds for every possible column selection
as long as the selection rule and the block agree on the two sides.
-/

noncomputable section
namespace RamseySeven.Lookup
open Gram Comparison.Cover

abbrev Channel := Tables → List Nat

def product (fs : Family) (c : Channel) (b i j : Nat) :=
  (fs b).val.valAt c i j

def correlation (fs : Family) (c : Channel) (l : Layout) (d a b : Nat) :=
  ∑ i ∈ Finset.range (count d),
    let x := subst l (i + start d)
    product fs c (block d) (remap x a) (remap x b)

theorem product_symm (fs : Family) (c : Channel) (b i j : Nat) :
    product fs c b i j = product fs c b j i := by
  unfold product Tables.valAt exactDot
  congr 1
  apply List.map_congr_left
  intro x _
  exact mul_comm _ _

theorem correlation_symm (fs : Family) (c : Channel) (l : Layout) (d a b : Nat) :
    correlation fs c l d a b = correlation fs c l d b a := by
  exact Finset.sum_congr rfl fun _ _ => product_symm _ _ _ _ _

theorem correlation_nonneg {I : Type} [Fintype I] (fs : Family) (c : Channel)
    (l : Layout) (d : Nat) (p : I → ℝ) (f : I → Nat) :
    0 ≤ ∑ i, ∑ j, p i * p j * (correlation fs c l d (f i) (f j) : ℝ) := by
  simp only [correlation,Int.cast_sum,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (count d))]
  exact Finset.sum_nonneg fun k _ =>
    gram_nonneg (c (fs (block d)).val) p
      (fun i => remap (subst l (k + start d)) (f i) % (fs (block d)).val.width)

private theorem accumulated (x : Nat → Nat) (a b c : Nat → Int) {l n : Nat}
    (h : ∀ i < n, Packed (x i) (a i) (b i) (c i) l) :
    Packed (over x n) (∑ i ∈ Finset.range n, a i) (∑ i ∈ Finset.range n, b i)
      (∑ i ∈ Finset.range n, c i) (n*l) := by
  induction n with
  | zero => simpa [over] using Packed.zero 0
  | succ n ih =>
    simp only [Finset.sum_range_succ, Nat.succ_mul]
    change Packed (x n + over x n) _ _ _ _
    rw [Nat.add_comm,add_comm _ (a n),add_comm _ (b n),add_comm _ (c n),Nat.add_comm (n*l)]
    rw [Nat.add_comm (over x n)]
    exact (h n (by omega)).add (ih fun i hi => h i (by omega))

theorem encode_correlation (fs : Family) (l : Layout) (d a b : Nat) :
    Packed (contribution fs l d a b)
      (correlation fs Tables.xs l d a b) (correlation fs Tables.ys l d a b)
      (correlation fs Tables.zs l d a b) 1023 := by
  refine Packed.mono (l := count d * 1) (accumulated _ _ _ _ ?_) ?_
  · intro i _
    exact Packed.one (verify_entry (fs (block d)).property _ _)
  · rw [Nat.mul_one]
    exact Nat.and_le_left

def Plan.size (p : Plan) := p.layout.splits.length
def Plan.split (p : Plan) (i : Nat) := p.layout.splits.getD i ⟨0,0,0⟩

def Accurate (p : Plan) : Prop := ∀ i < p.size, basis p (p.split i) i = true

def localSum (fs : Family) (c : Channel) (l : Layout) (s : Split) (g : Nat) :=
  correlation fs c l (descriptor l g s) (gather g s.left l.bits) (gather g s.right l.bits)

def subtotal (fs : Family) (c : Channel) (p : Plan) (g : Nat) :=
  ∑ i ∈ Finset.range p.size, localSum fs c p.layout (p.split i) g

theorem encode_subtotal (fs : Family) {p : Plan} (ok : Accurate p)
    {g : Nat} (hg : g < 2^28) :
    Packed (combined fs p g)
      (subtotal fs Tables.xs p g) (subtotal fs Tables.ys p g)
      (subtotal fs Tables.zs p g) (p.size*1023) := by
  refine accumulated _ _ _ _ ?_
  intro i hi
  obtain ⟨r,a,b⟩ := basis_spec (ok i hi) hg
  change Packed (contribution fs p.layout (select p.layout (topBits (proj g p i)))
    (fstBits (proj g p i)) (sndBits (proj g p i))) _ _ _ _
  rw [r,a,b]
  exact encode_correlation fs p.layout _ _ _

def weight (fs : Family) (c : Channel) (s : Scheme) (g : Nat) :=
  72 * subtotal fs c s.two g + (8 * subtotal fs c s.four g + 2 * subtotal fs c s.six g)

theorem read_charge (fs : Family) {s : Scheme} (h₂ : Accurate s.two)
    (h₄ : Accurate s.four) (h₆ : Accurate s.six)
    (size : 72 * (s.two.size*1023) + (8 * (s.four.size*1023) + 2 * (s.six.size*1023)) < 2^30)
    {g : Nat} (hg : g < 2^28) :
    readLane (charge fs s g) 0 = weight fs Tables.xs s g ∧
    readLane (charge fs s g) 1 = weight fs Tables.ys s g ∧
    readLane (charge fs s g) 2 = weight fs Tables.zs s g := by
  exact (((encode_subtotal fs h₂ hg).scale 72).add
    (((encode_subtotal fs h₄ hg).scale 8).add
      ((encode_subtotal fs h₆ hg).scale 2))).read size

end RamseySeven.Lookup
