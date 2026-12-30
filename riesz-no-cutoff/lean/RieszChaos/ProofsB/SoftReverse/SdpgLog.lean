module

public import RieszChaos.ProofsB.SoftUniform.T5bFieldClean
public import RieszChaos.ProofsB.ExactCoulombIdentityFrame
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.SoftFlowTransport

/-! # S1 of `sdpg_comparison`: the log-density difference along the regularised characteristics
(prefix `sdpg_`)

For `d = softCutoffScale σ N`, `γ r = Φ N r t y` (the regularised characteristic through `y` at
time `t`), `F r = f r (γ r)`, `G r = fd N r (γ r)`: the Vlasov equation of `fd N` along `γ` gives
`d/dr log G = 0`, the Vlasov equation of `f` gives `d/dr log F = ⟪ψ_f, E^N - E⟫`, and
`|E^N - E| ≤ C d`, `|ψ_f| ≤ B.score_bound`, so `|log fd N t y - log f t y| ≤ T0 C d B.score_bound`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- Derivative of `s ↦ g s (γ s)` along a curve `γ` with within-derivative `w` on `[0,T0]`. -/
lemma sdpg_hasDerivWithin_curve {T0 : ℝ} {g : ℝ → Phase → ℝ}
    (hg : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)))
    {r : ℝ} (hr : r ∈ softTimeInterval T0) {γ : ℝ → Phase} {w : Phase}
    (hγ : HasDerivWithinAt γ w (softTimeInterval T0) r) :
    HasDerivWithinAt (fun s : ℝ => g s (γ s))
      (fderivWithin ℝ (fun p : ℝ × Phase => g p.1 p.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (r, γ r) ((1 : ℝ), w)) (softTimeInterval T0) r := by
  have hmem : (r, γ r) ∈ softTimeInterval T0 ×ˢ (Set.univ : Set Phase) := ⟨hr, mem_univ _⟩
  have hD := ((hg.differentiableOn (by norm_num)) (r, γ r) hmem).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun s : ℝ => (s, γ s)) ((1 : ℝ), w) (softTimeInterval T0) r :=
    (hasDerivWithinAt_id r _).prodMk hγ
  have hmaps : MapsTo (fun s : ℝ => (s, γ s)) (softTimeInterval T0)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    fun s hs => ⟨hs, mem_univ _⟩
  exact hD.comp_hasDerivWithinAt r hcurve hmaps

/-- The within-derivative of the joint profile in a pure velocity direction is the slice derivative. -/
lemma sdpg_fderivWithin_slice {T0 : ℝ} {g : ℝ → Phase → ℝ}
    (hg : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)))
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (z : Phase)
    (hslice : DifferentiableAt ℝ (g t) z) (w : Phase) :
    fderivWithin ℝ (fun p : ℝ × Phase => g p.1 p.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (t, z) ((0 : ℝ), w) = fderiv ℝ (g t) z w := by
  have hmem : (t, z) ∈ softTimeInterval T0 ×ˢ (Set.univ : Set Phase) := ⟨ht, mem_univ _⟩
  have hD := ((hg.differentiableOn (by norm_num)) (t, z) hmem).hasFDerivWithinAt
  have hφ : HasFDerivAt (fun y : Phase => (t, y)) (ContinuousLinearMap.inr ℝ ℝ Phase) z :=
    hasFDerivAt_prodMk_right t z
  have hmaps : MapsTo (fun y : Phase => (t, y)) univ
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    fun y _ => ⟨ht, mem_univ _⟩
  have hc := hD.comp z hφ.hasFDerivWithinAt hmaps
  have hc' : HasFDerivAt (g t)
      ((fderivWithin ℝ (fun p : ℝ × Phase => g p.1 p.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) z := by
    rw [← hasFDerivWithinAt_univ]
    exact hc
  have heq := hc'.unique hslice.hasFDerivAt
  have := congrArg (fun L : Phase →L[ℝ] ℝ => L w) heq
  simpa using this

lemma sdpg_softCutoffScale_pos (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < softCutoffScale σ N := by
  unfold softCutoffScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

/-- **S1.** The log-density of the regularised profile and of the limiting profile differ by
`O(d_N)` along the regularised characteristics, uniformly in `t ∈ [0,T0]` and `y`. -/
theorem sdpg_log {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase)
    (hΦ : ∀ N : ℕ, 1 ≤ N → sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φ N)) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0, ∀ y : Phase,
      |Real.log (fd N t y) - Real.log (f t y)| ≤
        T0 * Cf * softCutoffScale σ N * B.score_bound := by
  obtain ⟨Cf, hCf0, hF⟩ := sun_field_diff_clean σ T0 χ B h.hσ0 h.hT0 h.cutoff
  refine ⟨Cf, hCf0, fun N hN t ht y => ?_⟩
  have hd0 : 0 < softCutoffScale σ N := sdpg_softCutoffScale_pos σ hN
  have hfl : SoftProfileCoulomb T0 f := h.limitingLegacy
  have hcl_f := hfl.classical
  have hcl_fd := h.regularised.toSoftRegularisedFamily.classical N
  have hsc := hcl_fd.contDiffOn
  -- the characteristic through `y` at time `t`
  let γ : ℝ → Phase := fun r => Φ N r t y
  have hγ : ∀ r ∈ softTimeInterval T0, HasDerivWithinAt γ
      (kernelVlasovField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) r (γ r))
      (softTimeInterval T0) r :=
    fun r hr => (hΦ N hN).deriv r hr t ht y
  have hposG : ∀ r ∈ softTimeInterval T0, 0 < fd N r (γ r) := fun r hr =>
    SoftRegularisedFamilyBounded.positive_at h.cutoff h.regularised N hr (γ r)
  have hposF : ∀ r ∈ softTimeInterval T0, 0 < f r (γ r) := fun r hr =>
    SoftProfileCoulomb.positive_at hfl hr (γ r)
  -- the regularised log-density is constant along its characteristic
  have hlogG : ∀ r ∈ softTimeInterval T0, HasDerivWithinAt
      (fun s : ℝ => Real.log (fd N s (γ s))) 0 (softTimeInterval T0) r := by
    intro r hr
    have h1 := sdpg_hasDerivWithin_curve hsc hr (hγ r hr)
    have hz : fderivWithin ℝ (fun p : ℝ × Phase => fd N p.1 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (r, γ r)
        ((1 : ℝ), kernelVlasovField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) r (γ r)) = 0 :=
      hcl_fd.equation r hr (γ r)
    rw [hz] at h1
    have h2 := h1.log (hposG r hr).ne'
    simpa using h2
  -- the field difference along the path
  let δ : ℝ → Pos := fun r =>
    kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) r (position (γ r)) -
      kernelRieszField (rieszKernel 2) f r (position (γ r))
  -- the limiting log-density has derivative `⟪ψ_f, E^N - E⟫` along the same path
  have hlogF : ∀ r ∈ softTimeInterval T0, HasDerivWithinAt
      (fun s : ℝ => Real.log (f s (γ s)))
      (inner ℝ (velocityScore f r (γ r)) (δ r)) (softTimeInterval T0) r := by
    intro r hr
    have h1 := sdpg_hasDerivWithin_curve hcl_f.contDiffOn hr (hγ r hr)
    have hsplit : ((1 : ℝ), kernelVlasovField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) r (γ r))
        = ((1 : ℝ), kernelVlasovField (rieszKernel 2) f r (γ r)) + ((0 : ℝ), ((0 : Pos), δ r)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp [kernelVlasovField]
      · simp only [kernelVlasovField, δ, Prod.snd_add]
        abel
    have he : fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (r, γ r)
        ((1 : ℝ), kernelVlasovField (rieszKernel 2) f r (γ r)) = 0 :=
      hcl_f.equation r hr (γ r)
    rw [hsplit, map_add, he, zero_add] at h1
    have hslice : DifferentiableAt ℝ (f r) (γ r) :=
      ((hfl.regularity.slice_contDiff r hr).differentiable (by simp)) (γ r)
    rw [sdpg_fderivWithin_slice hcl_f.contDiffOn hr (γ r) hslice] at h1
    rw [← soft_score_inner hfl hr (γ r) (δ r)] at h1
    have h2 := h1.log (hposF r hr).ne'
    rwa [mul_div_cancel_left₀ _ (hposF r hr).ne'] at h2
  have hDiff : ∀ r ∈ softTimeInterval T0, HasDerivWithinAt
      (fun s : ℝ => Real.log (f s (γ s)) - Real.log (fd N s (γ s)))
      (inner ℝ (velocityScore f r (γ r)) (δ r) - 0) (softTimeInterval T0) r :=
    fun r hr => (hlogF r hr).sub (hlogG r hr)
  have hbd : ∀ r ∈ softTimeInterval T0,
      |inner ℝ (velocityScore f r (γ r)) (δ r) - 0| ≤
        B.score_bound * (Cf * softCutoffScale σ N) := by
    intro r hr
    rw [sub_zero]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (h.limiting.score_bound r hr (γ r)) (hF h N hN r hr (position (γ r)))
      (norm_nonneg _) B.score_bound_nonneg
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => Real.log (f s (γ s)) - Real.log (fd N s (γ s)))
    (f' := fun r => inner ℝ (velocityScore f r (γ r)) (δ r) - 0)
    (C := B.score_bound * (Cf * softCutoffScale σ N)) (a := 0) (b := t)
    (fun r hr => (hDiff r ⟨hr.1, hr.2.trans ht.2⟩).mono
      (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩))
    (fun r hr => by
      rw [Real.norm_eq_abs]
      exact hbd r ⟨hr.1, hr.2.le.trans ht.2⟩)
  have hm := hmv t ⟨ht.1, le_rfl⟩
  have hγt : γ t = y := (hΦ N hN).identity t ht y
  have hγ0 : fd N 0 (γ 0) = f 0 (γ 0) := by rw [h.same_initial N]
  have hdiff : |Real.log (f t y) - Real.log (fd N t y)| ≤
      B.score_bound * (Cf * softCutoffScale σ N) * (t - 0) := by
    have hm' : ‖(Real.log (f t (γ t)) - Real.log (fd N t (γ t))) -
        (Real.log (f 0 (γ 0)) - Real.log (fd N 0 (γ 0)))‖ ≤
        B.score_bound * (Cf * softCutoffScale σ N) * (t - 0) := hm
    rw [hγ0, sub_self, sub_zero, hγt, Real.norm_eq_abs] at hm'
    exact hm'
  have e : T0 * Cf * softCutoffScale σ N * B.score_bound =
      B.score_bound * (Cf * softCutoffScale σ N) * T0 := by ring
  have hfin : B.score_bound * (Cf * softCutoffScale σ N) * (t - 0) ≤
      B.score_bound * (Cf * softCutoffScale σ N) * T0 :=
    mul_le_mul_of_nonneg_left (by linarith [ht.2])
      (mul_nonneg B.score_bound_nonneg (mul_nonneg hCf0 hd0.le))
  rw [abs_sub_comm, e]
  exact hdiff.trans hfin

end RieszChaos.ProofsB
