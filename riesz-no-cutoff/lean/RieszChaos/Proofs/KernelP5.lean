module

public import RieszChaos.Proofs.KernelP4

/-!
# Fréchet derivative of the Lp sections of a global kernel
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

set_option linter.unusedSectionVars false

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- The Lp-valued map `u ↦ [w ↦ G u w]` is Fréchet differentiable with derivative
`kpLpD`, provided `u ↦ G u w` has derivative `D u w` for each `w`, with the continuity and
bound hypotheses below. -/
theorem kp_Lp_hasFDerivAt {G : Phase → Phase → ℝ} {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hGc : Continuous (fun p : Phase × Phase => G p.1 p.2))
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2))
    (hφ : ∀ w u, HasFDerivAt (fun u' => G u' w) (D u w) u)
    {C : ℝ} (hC : ∀ u w, ‖D u w‖ ≤ C) {Fz : Phase → Lp ℝ 2 μ}
    (hFz : ∀ u, (Fz u : Phase → ℝ) =ᵐ[μ] fun w => G u w) (z : Phase) :
    HasFDerivAt Fz (kpLpD (μ := μ) hDc hC z) z := by
  have hcontG : ∀ v : Phase, Continuous fun w => G v w := fun v =>
    hGc.comp (continuous_const.prodMk continuous_id)
  have hcontD : ∀ v h : Phase, Continuous fun w => D v w h := fun v h =>
    (hDc.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hcontR : ∀ h : Phase, Continuous fun w => G (z + h) w - G z w - D z w h := fun h =>
    ((hcontG _).sub (hcontG _)).sub (hcontD z h)
  -- the remainder as an a.e. identity
  have hRae : ∀ h : Phase, ∀ᵐ w ∂μ,
      ((Fz (z + h) - Fz z - kpLpD (μ := μ) hDc hC z h : Lp ℝ 2 μ) : Phase → ℝ) w
        = G (z + h) w - G z w - D z w h := by
    intro h
    filter_upwards [Lp.coeFn_sub (Fz (z + h)) (Fz z),
      Lp.coeFn_sub (Fz (z + h) - Fz z) (kpLpD (μ := μ) hDc hC z h), hFz (z + h), hFz z,
      MemLp.coeFn_toLp (kp_memLp_D (μ := μ) hDc hC z h)] with w e1 e2 e3 e4 e5
    have e6 : ((kpLpD (μ := μ) hDc hC z h : Lp ℝ 2 μ) : Phase → ℝ) w = D z w h := e5
    rw [e2, Pi.sub_apply, e1, Pi.sub_apply, e3, e4, e6]
  have hsq : ∀ h : Phase, ‖Fz (z + h) - Fz z - kpLpD (μ := μ) hDc hC z h‖ ^ 2
      = ∫ w, (G (z + h) w - G z w - D z w h) ^ 2 ∂μ := by
    intro h
    rw [kp_norm_sq_eq]
    apply integral_congr_ae
    filter_upwards [hRae h] with w hw
    rw [hw]
  -- pointwise convergence of the difference quotient
  have hpt : ∀ w, Tendsto (fun h : Phase => (G (z + h) w - G z w - D z w h) / ‖h‖)
      (𝓝[≠] (0 : Phase)) (𝓝 0) := by
    intro w
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun u => D u w) z :=
      (hDc.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ, hδ, hδD⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (by linarith)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : Phase) hδ),
      self_mem_nhdsWithin] with h hball hne
    have hhδ : ‖h‖ < δ := by rw [← dist_zero_right]; exact hball
    have hh : 0 < ‖h‖ := norm_pos_iff.2 hne
    have hb : ∀ θ ∈ Icc (0 : ℝ) 1, ‖D (z + θ • h) w - D z w‖ ≤ ε / 2 := by
      intro θ hθ
      have hd : dist (z + θ • h) z < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hθ.1]
        nlinarith [hθ.1, hθ.2, norm_nonneg h, hhδ]
      have := hδD hd
      rw [dist_eq_norm] at this
      exact this.le
    have hk := kp_pointwise (φ := fun u => G u w) (Dφ := fun u => D u w)
      (fun u => hφ w u) z h hb
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (norm_nonneg h), div_lt_iff₀ hh]
    nlinarith [hk, hh]
  -- uniform bound of the difference quotient
  have hbd : ∀ h : Phase, h ≠ 0 → ∀ w, |G (z + h) w - G z w - D z w h| ≤ (2 * C) * ‖h‖ := by
    intro h _ w
    exact kp_pointwise (φ := fun u => G u w) (Dφ := fun u => D u w)
      (fun u => hφ w u) z h (ε := 2 * C)
      (fun θ _ => (norm_sub_le _ _).trans (by linarith [hC (z + θ • h) w, hC z w]))
  have hDCT : Tendsto (fun h : Phase => ∫ w, ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2 ∂μ)
      (𝓝[≠] (0 : Phase)) (𝓝 0) := by
    have hmeas : ∀ᶠ h in 𝓝[≠] (0 : Phase),
        AEStronglyMeasurable (fun w => ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2) μ :=
      Eventually.of_forall fun h =>
        ((((hcontR h).div_const ‖h‖).pow 2)).aestronglyMeasurable
    have hbd' : ∀ᶠ h in 𝓝[≠] (0 : Phase), ∀ᵐ w ∂μ,
        ‖((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2‖ ≤ (2 * C) ^ 2 := by
      refine eventually_nhdsWithin_of_forall fun h hne => ae_of_all _ fun w => ?_
      have hne' : h ≠ 0 := hne
      have hpos : 0 < ‖h‖ := norm_pos_iff.2 hne'
      have habs : |(G (z + h) w - G z w - D z w h) / ‖h‖| ≤ 2 * C := by
        rw [abs_div, abs_of_nonneg hpos.le, div_le_iff₀ hpos]
        exact hbd h hne' w
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hlim' : ∀ᵐ w ∂μ, Tendsto (fun h : Phase =>
        ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2) (𝓝[≠] (0 : Phase)) (𝓝 0) := by
      refine ae_of_all _ fun w => ?_
      have := (hpt w).pow 2
      simpa using this
    have := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (l := 𝓝[≠] (0 : Phase))
      (F := fun h w => ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (2 * C) ^ 2) hmeas hbd' (integrable_const _) hlim'
    simpa using this
  -- the little-o estimate
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine isLittleO_iff.2 fun c hc => ?_
  have hev : ∀ᶠ h in 𝓝[≠] (0 : Phase),
      (∫ w, ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2 ∂μ) < c ^ 2 :=
    (tendsto_order.1 hDCT).2 (c ^ 2) (by positivity)
  have hA : ∀ᶠ h in 𝓝 (0 : Phase), ∫ w, (G (z + h) w - G z w - D z w h) ^ 2 ∂μ
      ≤ c ^ 2 * ‖h‖ ^ 2 := by
    filter_upwards [eventually_nhdsWithin_iff.1 hev] with h hh
    by_cases h0 : h = 0
    · subst h0
      simp
    · have hne : h ∈ ({0} : Set Phase)ᶜ := by simpa using h0
      have h1 := hh hne
      have hpos : 0 < ‖h‖ ^ 2 := by
        have : 0 < ‖h‖ := norm_pos_iff.2 h0
        positivity
      have hid : ∫ w, ((G (z + h) w - G z w - D z w h) / ‖h‖) ^ 2 ∂μ
          = (∫ w, (G (z + h) w - G z w - D z w h) ^ 2 ∂μ) / ‖h‖ ^ 2 := by
        simp only [div_pow]
        rw [integral_div]
      rw [hid, div_lt_iff₀ hpos] at h1
      exact h1.le
  filter_upwards [hA] with h hh
  show ‖Fz (z + h) - Fz z - kpLpD (μ := μ) hDc hC z h‖ ≤ c * ‖h‖
  have hcn : 0 ≤ c * ‖h‖ := mul_nonneg hc.le (norm_nonneg h)
  refine (sq_le_sq₀ (norm_nonneg _) hcn).1 ?_
  rw [hsq h, mul_pow]
  exact hh

/-- The partial derivative of `u ↦ K r u w` as a map `Phase →L ℝ`. -/
noncomputable def kpDsec {Kx : ℝ → Phase → Phase → ℝ} (r : ℝ) (u w : Phase) :
    Phase →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (u, w)).comp
    (ContinuousLinearMap.inl ℝ Phase Phase)

/-- The partial derivative of `u ↦ K r w u` as a map `Phase →L ℝ`. -/
noncomputable def kpDsecL {Kx : ℝ → Phase → Phase → ℝ} (r : ℝ) (u w : Phase) :
    Phase →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (w, u)).comp
    (ContinuousLinearMap.inr ℝ Phase Phase)

variable {Kx : ℝ → Phase → Phase → ℝ}

lemma kpDsec_cont (hK : GlobalKernel μ Kx) (r : ℝ) :
    Continuous (fun p : Phase × Phase => kpDsec (Kx := Kx) r p.1 p.2) := by
  have h1 : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) p) :=
    hK.dcont.comp (continuous_const.prodMk continuous_id)
  exact h1.clm_comp continuous_const

lemma kpDsecL_cont (hK : GlobalKernel μ Kx) (r : ℝ) :
    Continuous (fun p : Phase × Phase => kpDsecL (Kx := Kx) r p.1 p.2) := by
  have h1 : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (p.2, p.1)) :=
    (hK.dcont.comp (continuous_const.prodMk continuous_id)).comp
      (continuous_swap)
  exact h1.clm_comp continuous_const

lemma kpDsec_bound (hK : GlobalKernel μ Kx) (r : ℝ) (u w : Phase) :
    ‖kpDsec (Kx := Kx) r u w‖ ≤ hK.dbd.choose * ‖ContinuousLinearMap.inl ℝ Phase Phase‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hK.dbd.choose_spec.2 r (u, w)) (norm_nonneg _))

lemma kpDsecL_bound (hK : GlobalKernel μ Kx) (r : ℝ) (u w : Phase) :
    ‖kpDsecL (Kx := Kx) r u w‖ ≤ hK.dbd.choose * ‖ContinuousLinearMap.inr ℝ Phase Phase‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hK.dbd.choose_spec.2 r (w, u)) (norm_nonneg _))

/-- Derivative of `u ↦ Kx r u w` along the first slot. -/
lemma kpDsec_hasFDerivAt (hK : GlobalKernel μ Kx) (r : ℝ) (w u : Phase) :
    HasFDerivAt (fun u' => Kx r u' w) (kpDsec (Kx := Kx) r u w) u := by
  have hF : HasFDerivAt (fun q : Phase × Phase => Kx r q.1 q.2) (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (u, w)) (u, w) :=
    ((hK.diff r).differentiable one_ne_zero (u, w)).hasFDerivAt
  exact hF.comp u (hasFDerivAt_prodMk_left u w)

/-- Derivative of `u ↦ Kx r w u` along the second slot. -/
lemma kpDsecL_hasFDerivAt (hK : GlobalKernel μ Kx) (r : ℝ) (w u : Phase) :
    HasFDerivAt (fun u' => Kx r w u') (kpDsecL (Kx := Kx) r u w) u := by
  have hF : HasFDerivAt (fun q : Phase × Phase => Kx r q.1 q.2)
      (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (w, u)) (w, u) :=
    ((hK.diff r).differentiable one_ne_zero (w, u)).hasFDerivAt
  exact hF.comp u (hasFDerivAt_prodMk_right w u)

/-- The section `u ↦ kpSec r u` is `C¹`-differentiable with derivative `kpLpD`. -/
theorem kpSec_hasFDerivAt (hK : GlobalKernel μ Kx) (r : ℝ) (z : Phase) :
    HasFDerivAt (fun u => kpSec hK r u)
      (kpLpD (μ := μ) (kpDsec_cont (μ := μ) hK r) (kpDsec_bound hK r) z) z :=
  kp_Lp_hasFDerivAt (G := fun u w => Kx r u w) (D := fun u w => kpDsec (Kx := Kx) r u w)
    (hK.cont.comp (continuous_const.prodMk continuous_id))
    (kpDsec_cont hK r) (fun w u => kpDsec_hasFDerivAt hK r w u)
    (kpDsec_bound hK r) (fun u => kpSec_ae hK r u) z

end RieszChaos.Proofs
