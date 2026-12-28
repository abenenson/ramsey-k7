import RamseySeven.Comparison.Twins

/-! # Uniform slack in the complementary-degree comparison

The unused second coordinate of each point can be fixed at zero.
The tube lemma supplies a single target neighbourhood for the entire box.
-/

noncomputable section
namespace RamseySeven.Mark
open Filter Set Topology
set_option maxHeartbeats 350000

private abbrev Domain := ℝ × ℝ × ℝ

private def box : Set Domain :=
  Icc (17/64) (1/2) ×ˢ Icc 0 1 ×ˢ Icc 0 1

private def left (z : Domain) : Point := ⟨z.1, 0, z.1 * z.2.1⟩
private def right (z : Domain) : Point := ⟨1-z.1, 0, (1-z.1) * z.2.2⟩

variable {t : Ticket} {n : ℕ} {rs : List Rate} {c : ℝ}

private theorem phi_cont (r : Rate) (X : ℝ × Domain → Point)
    (hd : Continuous fun p => (X p).d) (ha : Continuous fun p => (X p).a) :
    Continuous fun p => phi t n p.1 r (X p) := by
  have hh : Continuous fun p => (X p).h := hd.sub ha
  have hf (i : ℕ) : Continuous fun p => form t i (X p).d (X p).h := by
    unfold form
    fun_prop
  have hp : Continuous fun p => polynomial t (X p) := by
    unfold polynomial
    fun_prop
  have hb : Continuous fun p => beta t (X p) := by
    unfold beta
    fun_prop
  have ho : Continuous fun p => offset t (X p) :=
    (continuous_const.sub ((hf 190).add (hf 205))).sub
      (continuous_const.mul ((hd.pow 2).sub ha))
  have hc : Continuous fun p => floorCost t n r (X p) := by
    unfold floorCost bill weight
    fun_prop
  exact hd.mul (hc.add (continuous_fst.mul ho))

private theorem tube (f : ℝ × Domain → ℝ) (hf : Continuous f)
    (h0 : ∀ z ∈ box, 0 < f (c,z)) : ∀ᶠ u in 𝓝 c, ∀ z ∈ box, 0 < f (u,z) := by
  have h : {c} ×ˢ box ⊆ {p | 0 < f p} := by
    rintro ⟨u,z⟩ ⟨hu,hz⟩
    change u = c at hu
    subst u
    exact h0 z hz
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨U,V,o,_,hu,hv,H⟩ := generalized_tube_lemma (s := {c})
    (n := {p | 0 < f p}) isCompact_singleton hb
    (isOpen_lt continuous_const hf) h
  exact eventually_of_mem (o.mem_nhds (hu (mem_singleton c))) fun u hU z hz =>
    H (show (u,z) ∈ U ×ˢ V from ⟨hU,hv hz⟩)

private theorem stable (ok : Twins t n rs c) (r : Rate) (hr : r ∈ rs)
    (s : Rate) (hs : s ∈ rs) :
    ∀ᶠ u in 𝓝 c, ∀ z ∈ box, 0 < phi t n u r (left z) + phi t n u s (right z) := by
  apply tube (fun p => phi t n p.1 r (left p.2) + phi t n p.1 s (right p.2))
  · exact (phi_cont (t := t) (n := n) r (fun p => left p.2)
      continuous_snd.fst (continuous_snd.fst.mul continuous_snd.snd.fst)).add
      (phi_cont (t := t) (n := n) s (fun p => right p.2)
        (continuous_const.sub continuous_snd.fst)
        ((continuous_const.sub continuous_snd.fst).mul continuous_snd.snd.snd))
  rintro ⟨x,a,b⟩ hx
  change x ∈ Icc (17/64) (1/2) ∧ a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 at hx
  obtain ⟨⟨l,u⟩,⟨al,au⟩,bl,bu⟩ := hx
  have g : 0 ≤ x := by linarith
  have k : 0 ≤ 1-x := by linarith
  have hd : Inside x := ⟨l,by linarith⟩
  have he : Inside (1-x) := ⟨by linarith,by linarith⟩
  exact ok ⟨x,0,x*a⟩ ⟨1-x,0,(1-x)*b⟩
    ⟨hd,mul_nonneg g al,mul_le_of_le_one_right g au⟩
    ⟨he,mul_nonneg k bl,mul_le_of_le_one_right k bu⟩ u rfl r hr s hs

/-- One increase works for every pair of lines and all finite orders. -/
theorem Twins.raise (ok : Twins t n rs c) (hc : c < 251/100) :
    ∃ u, c < u ∧ u ≤ 251/100 ∧ Twins t n rs u := by
  have all : ∀ᶠ u in 𝓝 c, ∀ r ∈ rs.toFinset, ∀ s ∈ rs.toFinset, ∀ z ∈ box,
      0 < phi t n u r (left z) + phi t n u s (right z) :=
    (eventually_all_finset _).2 fun r hr => (eventually_all_finset _).2 fun s hs =>
      stable ok r (List.mem_toFinset.mp hr) s (List.mem_toFinset.mp hs)
  obtain ⟨u,hu,H,k⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] c, u ∈ Ioi c).and
    ((all.and (eventually_lt_nhds hc)).filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ u in 𝓝[>] c, u ∈ Ioi c ∧ _).exists
  refine ⟨u,hu,le_of_lt k,?_⟩
  rintro ⟨x,e,a⟩ ⟨y,f,b⟩ ⟨⟨l,_⟩,ha,ha'⟩ ⟨_,hb,hb'⟩ h eq r hr s hs
  change y = 1-x at eq
  subst y
  change 17/64 ≤ x at l
  change x ≤ 1/2 at h
  have g : 0 < x := by linarith
  have j : 0 < 1-x := by linarith
  have p := H r (List.mem_toFinset.mpr hr) s (List.mem_toFinset.mpr hs)
    (x,a/x,b/(1-x)) ⟨⟨l,h⟩,⟨div_nonneg ha g.le,(div_le_one g).mpr ha'⟩,
      div_nonneg hb j.le,(div_le_one j).mpr hb'⟩
  simp only [left,right,mul_div_cancel₀ _ g.ne',mul_div_cancel₀ _ j.ne'] at p
  exact p

end RamseySeven.Mark
