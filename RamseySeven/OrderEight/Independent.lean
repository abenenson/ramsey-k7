import RamseySeven.OrderEight.Bits
import RamseySeven.OrderEight.Lookup.Column

/-! # Sampling the root and the two extensions independently -/

noncomputable section
namespace RamseySeven.Lookup
open Comparison Cover Flags
open scoped Classical

def orderedBy (k : Nat) (u : Fin 8) := vertex k u

def distinct (k : Nat) :=
  every (fun j => every (fun i => !(vertex k i == vertex k j)) j) 8

theorem distinct_inj {k : Nat} (h : distinct k = true) : Function.Injective (orderedBy k) := by
  have f (i j : Fin 8) (lt : i < j) : orderedBy k i ≠ orderedBy k j := by
    have := every_spec (every_spec h j.isLt) (show i.val < j.val from lt)
    simpa [orderedBy] using this
  intro i j eq
  rcases lt_trichotomy i j with l|l|l
  · exact (f i j l eq).elim
  · exact l
  · exact (f j i l eq.symm).elim

def permOf {k : Nat} (h : distinct k = true) : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective (orderedBy k) (Finite.injective_iff_bijective.mp (distinct_inj h))

def fits (p base n : Nat) (f : Fin 8 → Fin 8) :=
  every (fun i =>
    let j := source p i
    let x := f (low (base+i))
    let y := f (high (base+i))
    Nat.ble (Nat.add j 1) 28 &&
      (((low j == x) && (high j == y)) || ((low j == y) && (high j == x)))) n

variable {α : Type}

def piece (b : Graph α) (v : Fin 8 → α) (base n : Nat) :=
  assemble (fun i => b (v (low (base+i))) (v (high (base+i)))) n

theorem fits_eq {p base n : Nat} {f : Fin 8 → Fin 8} (h : fits p base n f = true)
    {b : Graph α} (hb : Catalogue.Symmetric b) (v : Fin 8 → α) :
    gather (code (pull b v)) p n = piece b (v ∘ f) base n := by
  apply same_bits (gather_lt _ _ _) (assemble_lt _ _)
  intro i hi
  have e := every_spec h hi
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, beq_iff_eq] at e
  rw [gather_bit _ _ hi, code_bit _ e.1, pull, assemble_bit, decide_eq_true hi,
    Bool.true_and]
  rcases e.2 with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y]; rfl
  rw [x,y,hb]; rfl

/-- A fixed pattern of queries on abstract root and tail positions. -/
structure Shape where
  roots : Nat
  extra : Nat
  order : (Fin roots ⊕ Fin extra ⊕ Fin extra) ≃ Fin 8
  root : Fin 8 → Fin roots
  ext : Fin 8 → Fin roots ⊕ Fin extra

def regular (t m : Nat) [NeZero t] [NeZero m] (e : t + (m+m) = 8) : Shape :=
  ⟨t,m, ((Equiv.sumCongr (Equiv.refl (Fin t)) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr e), fun i => Fin.ofNat t i,
    fun i => if i.val < t then Sum.inl (Fin.ofNat t i)
      else Sum.inr (Fin.ofNat m (i.val-t))⟩

def arranged (l : Layout) (s : Split) (q : Shape) (k : Nat) :=
  let f := orderedBy k ∘ q.order
  distinct k &&
    fits s.root 0 l.roots (f ∘ Sum.inl ∘ q.root) &&
    fits s.left l.roots l.bits (f ∘ left ∘ q.ext) &&
    fits s.right l.roots l.bits (f ∘ right ∘ q.ext)

def experiment (b : Graph α) (fs : Family) (c : Channel) (l : Layout) (q : Shape)
    (v : Fin q.roots ⊕ Fin q.extra ⊕ Fin q.extra → α) : ℝ :=
  correlation fs c l (select l (piece b (v ∘ Sum.inl ∘ q.root) 0 l.roots))
    (piece b (v ∘ left ∘ q.ext) l.roots l.bits)
    (piece b (v ∘ right ∘ q.ext) l.roots l.bits)

variable [Fintype α] {p : α → ℝ} {b : Graph α}

theorem experiment_nonneg (hp : Law p) (b : Graph α)
    (fs : Family) (c : Channel) (l : Layout) (q : Shape) :
    0 ≤ draw p (experiment b fs c l q) := by
  rw [disjoint]
  apply draw_nonneg hp
  intro u
  rw [disjoint]
  let d := select l (piece b (u ∘ q.root) 0 l.roots)
  let f (x : Fin q.extra → α) := piece b (Sum.elim u x ∘ q.ext) l.roots l.bits
  have E (x y : Fin q.extra → α) :
      experiment b fs c l q (Sum.elim u (Sum.elim x y)) =
        (correlation fs c l d (f x) (f y) : ℝ) := by
    have hx : Sum.elim u (Sum.elim x y) ∘ left = Sum.elim u x := by
      funext i; cases i <;> rfl
    have hy : Sum.elim u (Sum.elim x y) ∘ right = Sum.elim u y := by
      funext i; cases i <;> rfl
    unfold experiment
    rw [← Function.comp_assoc _ left,← Function.comp_assoc _ right,hx,hy]
    rfl
  simp_rw [E]
  unfold draw
  simp only [Finset.mul_sum, ← mul_assoc]
  exact correlation_nonneg fs c l d (fun v : Fin q.extra → α => ∏ i, p (v i)) f

theorem local_nonneg (hp : Law p) (hb : Catalogue.Symmetric b)
    {l : Layout} {s : Split} {q : Shape} {k : Nat} (h : arranged l s q k = true)
    (fs : Family) (c : Channel) :
    0 ≤ draw p (fun v => (localSum fs c l s (code (pull b v)) : ℝ)) := by
  simp only [arranged,Bool.and_eq_true] at h
  let e := q.order.trans (permOf h.1.1.1)
  have a := experiment_nonneg hp b fs c l q
  rw [← reindex p e] at a
  apply a.trans
  apply le_of_eq
  congr 1
  funext v
  unfold localSum descriptor
  rw [fits_eq h.1.1.2 hb, fits_eq h.1.2 hb, fits_eq h.2 hb]
  rfl

def ShapeCheck (plan : Plan) (q : Shape) (ks : Nat) (i : Nat) :=
  arranged plan.layout (plan.split i) q (field ks 24 16777215 i)

theorem subtotal_nonneg (hp : Law p) (hb : Catalogue.Symmetric b)
    {plan : Plan} {q : Shape} {ks : Nat}
    (h : ∀ i < plan.size, ShapeCheck plan q ks i = true)
    (fs : Family) (c : Channel) :
    0 ≤ draw p (fun v => (subtotal fs c plan (code (pull b v)) : ℝ)) := by
  simp only [subtotal, Int.cast_sum, draw, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun i hi => local_nonneg hp hb (h i (Finset.mem_range.mp hi)) fs c

end RamseySeven.Lookup
