import RamseySeven.Certificates.Base.BaseTest
import RamseySeven.OrderEight.Coverage.PairCover
import RamseySeven.OrderEight.Lookup.PlaneCheck
import RamseySeven.OrderEight.Transport.Orders
import RamseySeven.OrderEight.Squares
import RamseySeven.OrderEight.Routes

/-! # From pairwise integer inequalities to all finite iid laws -/

noncomputable section
namespace RamseySeven.Lookup
open Comparison Flags Cover Gram
open scoped Classical

def Stable {β : Type} (f : Nat → β) : Prop :=
  Adjacent (fun a => f (code a))

theorem Stable.reversed {β : Type} {f : Nat → β} (h : Stable f) :
    Stable (fun g => f (opposite g)) := by
  intro k a ha
  let e := Equiv.swap k.castSucc k.succ
  have hi : Catalogue.Symmetric (Catalogue.inv a) := by
    intro i j
    unfold Catalogue.inv
    rw [ha.1]
  have he : pull (erase (Catalogue.inv a)) e = erase (Catalogue.inv (pull a e)) := by
    funext i j
    simp [erase,pull,Catalogue.inv,e.injective.eq_iff]
  have r := h k _ (erased hi)
  change f (code (pull (erase (Catalogue.inv a)) e)) = f (code (erase (Catalogue.inv a))) at r
  rw [he, code_erase, code_erase, code_inv, code_inv] at r
  exact r

theorem mask_lt (i : Nat) : mask i < 2^28 := Nat.mod_lt _ (by decide)

theorem pair_transfer {P : Nat → Prop} (h : Stable P)
    (ok : ∀ i < 6178, P (mask i) ∧ P (opposite (mask i)))
    (a : G 8) (ha : Catalogue.Symmetric a) : P (code a) := by
  rw [← code_erase]
  apply paired pairCover h _ (erase a) (erased ha)
  intro i hi
  change P (code (graph 8 (mask i))) ∧ P (code (graph 8 (opposite (mask i))))
  rw [code_graph (mask_lt i), code_graph (show opposite (mask i) < 2^28 from Nat.xor_lt_two_pow (mask_lt i) (by decide))]
  exact ok i hi

def hits (ms : List Nat) (g : Nat) : ℝ := monoCount g ms
def loss (fs : Family) (c : Channel) (g : Nat) : ℝ := weight fs c scheme g

def Quote (fs : Family) (c : Channel) (q d : Int) (g : Nat) : Prop :=
  40320 * 10^12 * (d : ℝ) ≤
    (720 * 10^22) * hits sets5 g + (5040 * 10^19 * (q : ℝ)) * hits sets7 (opposite g) -
    loss fs c g

def Six (fs : Family) (c : Channel) (g : Nat) : Prop :=
  (33123924116 : ℝ) * 40320 * 10^9 ≤
    (1440 * 10^24) * (hits sets6 g + hits sets6 (opposite g)) -
    loss fs c g - loss fs c (opposite g)

theorem quote_of_price {fs : Family} {c : Channel} {q d : Int} {g i : Nat}
    (he : readLane (charge fs scheme g) i = weight fs c scheme g)
    (h : price g (charge fs scheme g) i q d = true) : Quote fs c q d g := by
  rw [price,decide_eq_true_eq,he] at h
  have w := Int.cast_le (R := ℝ) |>.mpr h
  push_cast at w
  unfold Quote hits loss
  change _ ≤ _ + _ * (monoCount (inverseMask g) sets7 : ℝ) - _
  linarith only [w]

private theorem six_cast (x y : Nat) (a b : Int)
    (h : (33123924116 : Int) * 40320 * 10^9 ≤
      ((x+y : Nat) : Int) * 1440 * 10^24 - a - b) :
    (33123924116 : ℝ) * 40320 * 10^9 ≤
      (1440 * 10^24) * ((x : ℝ) + y) - a - b := by
  have w := Int.cast_le (R := ℝ) |>.mpr h
  push_cast at w
  linarith only [w]

private theorem six_result (g w u : Nat) (h : sextic g w u = true) :
    (33123924116 : ℝ) * 40320 * 10^9 ≤
      (1440 * 10^24) * (hits sets6 g + hits sets6 (opposite g)) -
        (readLane w 2 : ℝ) - (readLane u 2 : ℝ) := by
  unfold sextic at h
  exact six_cast (monoCount g sets6) (monoCount (inverseMask g) sets6)
    (readLane w 2) (readLane u 2) (of_decide_eq_true h)

theorem six_of_checks {fs : Family} {c : Channel} {g : Nat}
    (he : readLane (charge fs scheme g) 2 = weight fs c scheme g)
    (hf : readLane (charge fs scheme (opposite g)) 2 = weight fs c scheme (opposite g))
    (h : sextic g (charge fs scheme g) (charge fs scheme (opposite g)) = true) :
    Six fs c g := by
  unfold Six loss
  rw [← he,← hf]
  exact six_result g (charge fs scheme g) (charge fs scheme (opposite g)) h

theorem Six.reverse {fs : Family} {c : Channel} {g : Nat}
    (h : Six fs c g) : Six fs c (opposite g) := by
  have e : opposite (opposite g) = g := by
    change g ^^^ 268435455 ^^^ 268435455 = _
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  unfold Six at *
  rw [e, add_comm (hits _ _), sub_right_comm]
  exact h

private theorem stable_loss (fs : Family) (c : Channel) : Stable (loss fs c) := by
  intro k a ha
  exact congrArg Int.cast (weight_invariant fs c k a ha)

theorem stable_quote (fs : Family) (c : Channel) (q d : Int) : Stable (Quote fs c q d) := by
  intro k a ha
  have u : Stable (hits sets5) := ready5.invariant
  have v : Stable (hits sets7) := ready7.invariant
  have h₅ := u k a ha
  have h₇ := v.reversed k a ha
  have w := stable_loss fs c k a ha
  dsimp only [Quote] at h₅ h₇ w ⊢
  rw [h₅,h₇,w]

theorem stable_six (fs : Family) (c : Channel) : Stable (Six fs c) := by
  intro k a ha
  have u : Stable (hits sets6) := ready6.invariant
  have h₁ := u k a ha
  have h₂ := u.reversed k a ha
  have w₁ := stable_loss fs c k a ha
  have w₂ := (stable_loss fs c).reversed k a ha
  dsimp only [Six] at h₁ h₂ w₁ w₂ ⊢
  rw [h₁,h₂,w₁,w₂]

end RamseySeven.Lookup
