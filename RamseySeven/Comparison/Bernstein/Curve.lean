import RamseySeven.Comparison.Bernstein.Bernstein

/-! # Certified lower bounds in the mixed coordinate -/

noncomputable section
namespace RamseySeven.Bernstein
set_option maxHeartbeats 1000000
set_option Elab.async false

def repeatRow {R : Type} (x : R) : Row R := ⟨x, x, x, x, x, x, x, x, x, x, x, x⟩

theorem atLine_const (n : ℤ) (x : ℝ) : atLine (repeatRow n) x = n := by
  simp only [atLine,repeatRow,mix,map]
  ring

def under (n : ℤ) (q : Line) := test (fun a b => decide (a ≤ b)) (repeatRow n) q

theorem under_sound {n : ℤ} {q : Line} (ok : under n q = true) {x : ℝ} (hx : InUnit x) :
    (n : ℝ) ≤ atLine q x := by
  rw [← atLine_const n x]
  apply mix_mono hx
  have h : each (fun a b : ℤ => (a : ℝ) ≤ b) (repeatRow n) q :=
    each_of_test (p := fun a b => decide (a ≤ b)) ok
      (fun _ _ h => Int.cast_le.mpr (of_decide_eq_true h))
  exact h

def curve : Nat → ℤ → Line → Bool :=
  Nat.rec (motive := fun _ => ℤ → Line → Bool) under fun _ f n q =>
    under n q || (decide (n ≤ q.c0) && decide (n ≤ q.c11) &&
      f (2048*n) (lower (· * ·) q) && f (2048*n) (higher (· * ·) q))

theorem left_domain {x : ℝ} (hx : InUnit x) (h : x ≤ 1/2) : InUnit (2*x) := by
  obtain ⟨_,_⟩ := hx
  constructor <;> linarith

theorem right_domain {x : ℝ} (hx : InUnit x) (h : 1/2 ≤ x) : InUnit (2*x-1) := by
  obtain ⟨_,_⟩ := hx
  constructor <;> linarith

theorem curve_sound {d : Nat} {n : ℤ} {q : Line} (ok : curve d n q = true)
    {x : ℝ} (hx : InUnit x) : (n : ℝ) ≤ atLine q x := by
  induction d generalizing n q x with
  | zero => exact under_sound ok hx
  | succ d ih =>
    change (under n q || (decide (n ≤ q.c0) && decide (n ≤ q.c11) &&
      curve d (2048*n) (lower (· * ·) q) &&
      curve d (2048*n) (higher (· * ·) q))) = true at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with ok|⟨⟨_,l⟩,r⟩
    · exact under_sound ok hx
    rcases le_total x (1/2) with h|h
    · have a := ih l (left_domain hx h)
      rw [line_lower,show 2*x/2=x by ring,Int.cast_mul,Int.cast_ofNat] at a
      linarith
    · have a := ih r (right_domain hx h)
      rw [line_higher,show (2*x-1+1)/2=x by ring,Int.cast_mul,Int.cast_ofNat] at a
      linarith

def band (q : Line) (a : Patch) := test (curve 32) q a

theorem band_sound {q : Line} {a : Patch} (ok : band q a = true)
    {x y : ℝ} (hx : InUnit x) (hy : InUnit y) : atLine q x ≤ atPatch a x y := by
  apply mix_mono hx
  have h : each (fun (n : ℤ) r => (n : ℝ) ≤ atLine r y) q a :=
    each_of_test (p := curve 32) ok (fun _ _ e => curve_sound e hy)
  exact h

/-- A terminal line is a proposed bound on the first colour. The second
    colour is checked against its pointwise complement with respect to one.
    For a sign test we can instead supply an all-zero first line. -/
inductive Mesh where
  | final (q : Line)
  | cut (left right : Mesh)

def target (side : Bool) (q : Line) : Line :=
  if side then map (fun v => 1-v) q else q

def limit (side : Bool) : Mesh → ℝ → ℝ
  | .final q, x => atLine (target side q) x
  | .cut l r, x =>
      if x ≤ 1/2 then limit side l (2*x) / 2048 else limit side r (2*x-1) / 2048

def fits (side : Bool) (m : Mesh) : Patch → Bool :=
  Mesh.rec (motive := fun _ => Patch → Bool)
    (fun q a => band (target side q) a)
    (fun _ _ left right a => left (lower times a) && right (higher times a)) m

theorem fits_sound {side : Bool} {m : Mesh} {a : Patch}
    (ok : fits side m a = true) {x y : ℝ} (hx : InUnit x) (hy : InUnit y) :
    limit side m x ≤ atPatch a x y := by
  induction m generalizing a x with
  | final q => exact band_sound ok hx hy
  | cut l r hl hr =>
    change (fits side l (lower times a) && fits side r (higher times a)) = true at ok
    rw [limit]
    split
    · rename_i h
      have v := hl (Bool.and_eq_true_iff.mp ok).1 (left_domain hx h)
      rw [patch_lower,show 2*x/2=x by ring] at v
      linarith
    · rename_i h
      have v := hr (Bool.and_eq_true_iff.mp ok).2 (right_domain hx (le_of_not_ge h))
      rw [patch_higher,show (2*x-1+1)/2=x by ring] at v
      linarith

theorem gap (m : Mesh) (x : ℝ) : 0 < limit false m x + limit true m x := by
  induction m generalizing x with
  | final q =>
    have e : target false q + target true q = repeatRow 1 := by
      change plus q (map (fun v => 1-v) q) = _
      simp [plus,map,repeatRow]
    rw [limit,limit,← atLine_add,e,atLine_const]
    norm_num
  | cut l r hl hr =>
    rw [limit,limit]
    split
    · linarith [hl (2*x)]
    · linarith [hr (2*x-1)]

def zeros : Mesh → Bool :=
  Mesh.rec (motive := fun _ => Bool)
    (fun q => under 0 q) (fun _ _ l r => l && r)

theorem zeros_sound {m : Mesh} (ok : zeros m = true)
    {x : ℝ} (hx : InUnit x) : 0 ≤ limit false m x := by
  induction m generalizing x with
  | final q =>
    rw [limit]
    have h := under_sound (q := q) (n := 0) ok hx
    rw [Int.cast_zero] at h
    exact h
  | cut l r hl hr =>
    change (zeros l && zeros r) = true at ok
    rw [limit]
    split
    · rename_i h
      exact div_nonneg (hl (Bool.and_eq_true_iff.mp ok).1 (left_domain hx h)) (by norm_num)
    · rename_i h
      exact div_nonneg (hr (Bool.and_eq_true_iff.mp ok).2 (right_domain hx (le_of_not_ge h))) (by norm_num)

end RamseySeven.Bernstein
