import RamseySeven.Comparison.Prices

/-! # Strict comparison across complementary degrees

The two neighbours are drawn independently, one from each colour. The
product is left unnormalized so the computation works with the original
weights throughout.
-/

noncomputable section
namespace RamseySeven.Mark
open Comparison Flags Catalogue Sampling

def offset (t : Ticket) (X : Point) :=
  (t.b 236 : ℝ) - moments t X - (t.b 235 : ℝ) * X.n

def phi (t : Ticket) (n : Nat) (c : ℝ) (r : Rate) (X : Point) :=
  X.d * (floorCost t n r X + c * offset t X)

def Twins (t : Ticket) (n : Nat) (rates : List Rate) (c : ℝ) : Prop :=
  ∀ X Y, Allowed X → Allowed Y → X.d ≤ 1/2 → Y.d = 1-X.d →
  ∀ r ∈ rates, ∀ s ∈ rates, 0 < phi t n c r X + phi t n c s Y

variable {α : Type} [Fintype α] {p : α → ℝ} {b : Graph α}
  {t : Ticket} {n : Nat} {rates : List Rate} {c : ℝ}

theorem Twins.both (ok : Twins t n rates c) (X Y : Point) (hx : Allowed X) (hy : Allowed Y)
    (e : Y.d = 1-X.d) (r : Rate) (hr : r ∈ rates) (s : Rate) (hs : s ∈ rates) :
    0 < phi t n c r X + phi t n c s Y := by
  rcases le_total X.d (1/2) with h|h
  · exact ok X Y hx hy h e r hr s hs
  rw [add_comm]
  exact ok Y X hy hx (by linarith) (by linarith) s hs r hr

def tally (t : Ticket) (c : ℝ) (p : α → ℝ) (b : Graph α) (x y : α) :=
  10^8 * revenue t p b x y + c * offset t (point p b x y)

def market (b : Graph α) (n : Nat) (rates : List Rate) :=
  Pays (bit b) n rates ∧ SexticBound (bit b)

theorem tally_pair (hp : Law p) (hb : Symmetric b) (reg : Regular p b)
    (q : market b n rates) (q' : market (inv b) n rates) (sg : Signs t)
    (ok : Twins t n rates c) {x : α} (hx : 0 < p x) (y z : α) :
    0 < degree (bit b) p x * tally t c p b x y +
      degree (bit (inv b)) p x * tally t c p (inv b) x z := by
  have hi := flip_sym hb
  have ri := regular_flip hp reg
  obtain ⟨r,hr,a⟩ := floor_le sg hp hb reg q.1 q.2 hx y
  obtain ⟨s,hs,b'⟩ := floor_le sg hp hi ri q'.1 q'.2 hx z
  have h := ok.both _ _ (allowed hp hb reg hx y) (allowed hp hi ri hx z)
    (by change degree (bit (inv b)) p x = _; rw [bit_opp,deg_flip hp]; rfl) r hr s hs
  have d : 0 ≤ degree (bit b) p x := le_trans (by norm_num) (reg x hx).1
  have e : 0 ≤ degree (bit (inv b)) p x := le_trans (by norm_num) (ri x hx).1
  exact h.trans_le (add_le_add (mul_le_mul_of_nonneg_left (add_le_add a le_rfl) d)
    (mul_le_mul_of_nonneg_left (add_le_add b' le_rfl) e))

theorem positive_E {u f : α → ℝ} (hu : ∀ i, 0 ≤ u i) (s : 0 < mass u)
    (h : ∀ i, 0 < u i → 0 < f i) : 0 < E u f := by
  have exists_pos : ∃ i, 0 < u i := by
    by_contra! e
    exact s.not_ge (Finset.sum_nonpos fun i _ => e i)
  obtain ⟨i,hi⟩ := exists_pos
  apply Finset.sum_pos' _ ⟨i,Finset.mem_univ _,mul_pos hi (h i hi)⟩
  intro j _
  rcases (hu j).eq_or_lt with a|a
  · simp [← a]
  exact (mul_pos a (h j a)).le

theorem two_laws {u v : α → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (du : 0 < mass u) (dv : 0 < mass v) (f g : α → ℝ)
    (h : ∀ y z, 0 < mass u * f y + mass v * g z) :
    0 < E u f + E v g := by
  have pos : 0 < E u (fun y => E v fun z => mass u * f y + mass v * g z) :=
    positive_E hu du fun y _ => positive_E hv dv fun z _ => h y z
  have const (p : α → ℝ) (a : ℝ) : E p (fun _ => a) = mass p * a := by
    rw [E,← Finset.sum_mul,mass]
  simp only [E_add,const,E_mul] at pos
  apply pos_of_mul_pos_right _ (mul_pos du dv).le
  convert pos using 1
  ring

theorem focus_tally (hp : Law p) (hb : Symmetric b) (reg : Regular p b)
    (q : market b n rates) (q' : market (inv b) n rates) (sg : Signs t)
    (ok : Twins t n rates c) :
    0 < focus p b (tally t c p b) + focus p (inv b) (tally t c p (inv b)) := by
  rw [focus,focus,← E_add]
  apply positive_E hp.1 (by unfold mass; rw [hp.2]; norm_num)
  intro x hx
  have d : 0 < degree (bit b) p x := lt_of_lt_of_le (by norm_num) (reg x hx).1
  have e : 0 < degree (bit (inv b)) p x :=
    lt_of_lt_of_le (by norm_num) (regular_flip hp reg x hx).1
  have h := two_laws (pin_nn (bit_kernel hb) hp.1 x) (pin_nn (bit_kernel (flip_sym hb)) hp.1 x)
    d e (tally t c p b x) (tally t c p (inv b) x) (tally_pair hp hb reg q q' sg ok hx)
  simpa only [E,pin,mul_assoc] using h

end RamseySeven.Mark
