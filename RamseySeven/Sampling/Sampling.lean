-- Modified from jamesal1/ramsey_proofs
-- at 1f1bdfb46169602c71b3578d67855ac70e975eb0 (Apache-2.0). See NOTICE.
-- c89d/lean/Sampling.lean
module

public import RamseySeven.Sampling.Mass

/-! Sampling identities for a finite symmetric colour kernel. All sums are
   over labels, rather than injective positions. The two roots need not
   have distinct labels. -/
@[expose] public noncomputable section
namespace Comparison.Sampling

variable {α : Type} [Fintype α]

structure Kernel (W : α → α → ℝ) : Prop where
  symm : Sym W
  lo : ∀ i j, 0 ≤ W i j
  hi : ∀ i j, W i j ≤ 1

omit [Fintype α] in
theorem Kernel.flip {W : α → α → ℝ} (w : Kernel W) : Kernel (opp W) :=
  ⟨opp_sym w.symm, fun i j => sub_nonneg.mpr (w.hi i j),
    fun i j => sub_le_self 1 (w.lo i j)⟩

def mass (p : α → ℝ) := ∑ i, p i
def degree (W : α → α → ℝ) (p : α → ℝ) (s : α) := mass (pin W p s)
def both (W : α → α → ℝ) (p : α → ℝ) (s t : α) := pin W (pin W p s) t
def cross (W : α → α → ℝ) (p : α → ℝ) (s t : α) := pin (opp W) (pin W p s) t
def common (W : α → α → ℝ) (p : α → ℝ) (s t : α) := mass (both W p s t)
def mixed (W : α → α → ℝ) (p : α → ℝ) (s t : α) := mass (cross W p s t)

theorem decompose (W : α → α → ℝ) (p : α → ℝ) (s t : α) :
    common W p s t + mixed W p s t = degree W p s := by
  unfold common mixed degree mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold both cross pin opp
  ring

theorem deg_flip {p : α → ℝ} (hp : Law p) (W : α → α → ℝ) (s : α) :
    degree (opp W) p s = 1-degree W p s := by
  simp only [degree,mass,pin,opp,mul_sub,mul_one,Finset.sum_sub_distrib,hp.2]

theorem mixed_flip (W : α → α → ℝ) (p : α → ℝ) (s t : α) :
    mixed (opp W) p t s = mixed W p s t := by
  unfold mixed mass
  apply Finset.sum_congr rfl
  intro i _
  unfold cross pin opp
  ring

theorem K_scale (W : α → α → ℝ) (p : α → ℝ) (b : ℝ) (n : ℕ) :
    K W (fun x => b*p x) n = b^n * K W p n := by
  induction n generalizing p with
  | zero => simp [K]
  | succ n ih =>
    rw [K,K, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have q : pin W (fun x => b*p x) i = fun x => b * pin W p i x := by
      funext x; simp [pin,mul_assoc]
    rw [q,ih,pow_succ]
    ring

theorem normalized {p : α → ℝ} (hp : Law p) (q : α → ℝ) (hq : ∀ i, 0 ≤ q i) :
    ∃ r, Law r ∧ ∀ W n, K W q n = mass q ^ n * K W r n := by
  suffices ∃ r, Law r ∧ q = fun i => mass q * r i by
    obtain ⟨r,hr,e⟩ := this
    refine ⟨r,hr,fun W n => ?_⟩
    exact (congrArg (fun f => K W f n) e).trans (K_scale W r _ n)
  have m : 0 ≤ mass q := Finset.sum_nonneg (fun i _ => hq i)
  rcases m.eq_or_lt with h | h
  · refine ⟨p,hp,?_⟩
    funext i
    have z := Finset.single_le_sum (f := q) (fun i _ => hq i) (Finset.mem_univ i)
    change q i ≤ mass q at z
    rw [← h, zero_mul]
    exact le_antisymm (z.trans h.ge) (hq i)
  refine ⟨fun i => q i / mass q, ⟨fun i => div_nonneg (hq i) m, ?_⟩, ?_⟩
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ h.ne'
  · funext i; exact (mul_div_cancel₀ _ h.ne').symm

variable {W : α → α → ℝ} {p : α → ℝ}

omit [Fintype α] in
theorem pin_nn (w : Kernel W) (hp : ∀ i, 0 ≤ p i) (s i : α) :
    0 ≤ pin W p s i := mul_nonneg (hp _) (w.lo _ _)

theorem K_nn (w : Kernel W) (hp : ∀ i, 0 ≤ p i) (n : ℕ) : 0 ≤ K W p n := by
  induction n generalizing p with
  | zero => simp [K]
  | succ n ih =>
    rw [K]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (ih (pin_nn w hp i))

theorem range (w : Kernel W) (hp : Law p) (s t : α) :
    0 ≤ common W p s t ∧ 0 ≤ mixed W p s t ∧ degree W p s ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => pin_nn w (pin_nn w hp.1 s) t i,
    Finset.sum_nonneg fun i _ => pin_nn w.flip (pin_nn w hp.1 s) t i, ?_⟩
  exact (Finset.sum_le_sum (fun i _ =>
    mul_le_of_le_one_right (hp.1 i) (w.hi s i))).trans hp.2.le

theorem positive_K (w : Kernel W) (hp : ∀ x, 0 ≤ p x) (s : α)
    (hs : 0 < p s) (he : 0 < W s s) (n : ℕ) : 0 < K W p n := by
  induction n generalizing p with
  | zero => simp [K]
  | succ n ih =>
    rw [K]
    exact lt_of_lt_of_le (mul_pos hs (ih (pin_nn w hp s) (mul_pos hs he)))
      (Finset.single_le_sum (f := fun i => p i * K W (pin W p i) n)
        (fun i _ => mul_nonneg (hp i) (K_nn w (pin_nn w hp i) _)) (Finset.mem_univ s))

theorem mono_pos (w : Kernel W) (hp : Law p) (n : ℕ) : 0 < mono W p n := by
  obtain ⟨s,hs⟩ : ∃ i, 0 < p i := by
    by_contra! h
    have e : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith [hp.2]
  unfold mono
  rcases (w.lo s s).eq_or_lt with h|h
  · exact add_pos_of_nonneg_of_pos (K_nn w hp.1 n)
      (positive_K w.flip hp.1 s hs (by unfold opp; linarith) n)
  exact add_pos_of_pos_of_nonneg (positive_K w hp.1 s hs h n) (K_nn w.flip hp.1 n)

end Comparison.Sampling
