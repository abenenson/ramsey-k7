import RamseySeven.OrderEight.Independent
import RamseySeven.OrderEight.Transport.Relabel

/-! # Clique indicators on a prescribed list of subsets -/

noncomputable section
namespace RamseySeven.Lookup
open Comparison Flags Cover
open scoped Classical

def hit (g m : Nat) := Nat.sub 1 (Nat.sub m (Nat.land g m))

def complete (s : Fin 8 → Bool) (a : G 8) : Prop :=
  ∀ i j, i ≠ j → s i = true → s j = true → a i j = true

theorem has_edge (x y : Fin 8) (h : x ≠ y) : ∃ i : Fin 28,
    (low i = x ∧ high i = y) ∨ (low i = y ∧ high i = x) := by
  revert x y
  decide +kernel

def validMask (s : Fin 8 → Bool) (m : Nat) :=
  Nat.ble (Nat.add m 1) 268435456 && every (fun i =>
    m.testBit i == (s (low i) && s (high i))) 28

theorem hit_iff {s : Fin 8 → Bool} {m : Nat} (h : validMask s m = true)
    {a : G 8} (ha : Catalogue.Symmetric a) :
    code a &&& m = m ↔ complete s a := by
  simp only [validMask,Bool.and_eq_true,Nat.ble_eq] at h
  have hm : m < 2^28 := h.1
  have e (i : Nat) (hi : i < 28) :
      m.testBit i = (s (low i) && s (high i)) := beq_iff_eq.mp (every_spec h.2 hi)
  constructor
  · intro he x y ne hx hy
    obtain ⟨i,hi⟩ := has_edge x y ne
    have t := congrArg (fun g : Nat => g.testBit i) he
    simp only [Nat.testBit_and,e _ i.isLt,code_bit _ i.isLt] at t
    rcases hi with ⟨u,v⟩|⟨u,v⟩
    · simpa only [u,v,hx,hy,Bool.and_true] using t
    simpa only [u,v,hx,hy,Bool.and_true,ha y x] using t
  intro hc
  apply same_bits (Nat.and_lt_two_pow _ hm) hm
  intro i hi
  rw [Nat.testBit_and,code_bit _ hi,e i hi]
  have ne : low i ≠ high i := ne_of_lt (ordered ⟨i,hi⟩).1
  cases hl : s (low i) <;> cases hh : s (high i) <;> simp
  exact hc _ _ ne hl hh

theorem hit_eq {s : Fin 8 → Bool} {m : Nat} (h : validMask s m = true)
    {a : G 8} (ha : Catalogue.Symmetric a) :
    (hit (code a) m : ℝ) = Catalogue.yes (complete s a) := by
  change ((1 - (m - (code a &&& m)) : Nat) : ℝ) = _
  by_cases hc : complete s a
  · simp [Catalogue.yes,hc,(hit_iff h ha).mpr hc]
  have ne := mt (hit_iff h ha).mp hc
  have le : code a &&& m ≤ m := Nat.and_le_right
  rw [show 1 - (m - (code a &&& m)) = 0 by omega]
  simp [Catalogue.yes,hc]

theorem mono_sum (g : Nat) (ms : List Nat) :
    (monoCount g ms : ℝ) =
      ∑ i ∈ Finset.range ms.length, (hit g (ms.getD i 0) : ℝ) := by
  induction ms with
  | nil => simp [monoCount]
  | cons m ms ih =>
    change ((hit g m + monoCount g ms : Nat) : ℝ) = _
    rw [Nat.cast_add, ih,List.length_cons,Finset.sum_range_succ',add_comm]
    rfl

structure Sample where
  k : Nat
  r : Nat
  place : Fin 8 ≃ Fin k ⊕ Fin r

def sampleOf (k r : Nat) (h : 8 = k+r) : Sample :=
  ⟨k,r,(finCongr h).trans finSumFinEquiv.symm⟩

def side (q : Sample) (w : Nat) (x : Fin 8) := (q.place (orderedBy w x)).isLeft

def validSample (q : Sample) (w m : Nat) := distinct w && validMask (side q w) m

theorem complete_iff {q : Sample} {w : Nat} (d : distinct w = true) (a : G 8) :
    complete (side q w) a ↔ Catalogue.full a
      (fun i : Fin q.k => ((permOf d).trans q.place).symm (Sum.inl i)) := by
  let e := (permOf d).trans q.place
  have aux (i : Fin q.k) : side q w (e.symm (Sum.inl i)) = true := by
    change (e (e.symm (Sum.inl i))).isLeft = true
    rw [e.apply_symm_apply]
    rfl
  constructor
  · intro h i j ne
    exact h _ _ (fun eq => ne (Sum.inl.inj (e.symm.injective eq))) (aux i) (aux j)
  intro h x y ne hx hy
  change (e x).isLeft = true at hx
  change (e y).isLeft = true at hy
  cases ex : e x with
  | inr i => simp [ex] at hx
  | inl i =>
    cases ey : e y with
    | inr j => simp [ey] at hy
    | inl j =>
      have ij : i ≠ j := fun h => ne (e.injective (by rw [ex,ey,h]))
      change a _ _ = _
      have tx : e.symm (Sum.inl i) = x := e.symm_apply_eq.mpr ex.symm
      have ty : e.symm (Sum.inl j) = y := e.symm_apply_eq.mpr ey.symm
      rw [← tx,← ty]
      exact h i j ij

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}

theorem sample_score (hp : Law p) (hb : Catalogue.Symmetric b)
    {q : Sample} {w m : Nat} (h : validSample q w m = true) :
    draw p (fun v => (hit (code (pull b v)) m : ℝ)) = K (Catalogue.bit b) p q.k := by
  rw [validSample,Bool.and_eq_true] at h
  let e := ((permOf h.1).trans q.place).symm
  let f (v : Fin q.k ⊕ Fin q.r → α) := Catalogue.yes (Catalogue.full b (v ∘ Sum.inl))
  calc
    _ = draw p (fun v => f (v ∘ e)) := by
      congr 1
      funext v
      have hv : Catalogue.Symmetric (pull b v) := fun i j => hb (v i) (v j)
      rw [hit_eq h.2 hv, complete_iff h.1]
      rfl
    _ = draw p f := reindex p e f
    _ = _ := by
      rw [disjoint, Catalogue.K_iid hb]
      change draw p (fun u : Fin q.k → α =>
        draw p (fun _ : Fin q.r → α => Catalogue.yes (Catalogue.full b u))) = _
      simp only [draw_const hp]
      exact Finset.sum_congr rfl fun u _ => by simp [Catalogue.yes]

end RamseySeven.Lookup
