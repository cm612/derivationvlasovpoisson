module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Cent
public import RieszChaos.ProofsB.ZeroSub.Zsp11Grad1

/-!
# zsp_11: small velocity derivative of the cutoff-weighted integral `I`

With `I(z) = ∫ φ(u) Q(z,u) dμ(u)`, centring of `Q` and of its velocity derivative gives
`∇_v I(z) = -∫ (1 - φ(u)) ∇_v Q(z,u) dμ(u)`, hence
`‖∇_v I(z)‖ ≤ W G(z)^(-p) ∫ (1 - φ) a dμ`.
-/

@[expose] public section

open MeasureTheory Filter Set Metric

namespace RieszChaos.ProofsB

theorem zsp11_I_fderiv_small {μ : Measure RieszChaos.Phase} [IsProbabilityMeasure μ]
    {φ a G : RieszChaos.Phase → ℝ} {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {W p R : ℝ}
    (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hφc : Continuous φ) (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    (hφR : ∀ u, φ u ≠ 0 → ‖u‖ ≤ R)
    (hQ : ContDiff ℝ 1 (fun q : RieszChaos.Phase × RieszChaos.Phase => Q q.1 q.2))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ)
    (hcent : ∀ z, ∫ z', Q z z' ∂μ = 0)
    (hG : Continuous G) (ha0 : ∀ u, 0 ≤ a u) (ha : Integrable a μ)
    (hgb : ∀ z u, ‖RieszChaos.Proofs.beG Q z u‖ ≤ W * G z ^ (-p) * a u)
    (z : RieszChaos.Phase) (hG0 : 0 < G z) :
    ‖fderiv ℝ (fun v' : Pos => zsp11_I μ φ Q (z.1, v')) z.2‖ ≤
      W * G z ^ (-p) * ∫ u, (1 - φ u) * a u ∂μ := by
  obtain ⟨x, v⟩ := z
  have hPd : Differentiable ℝ (fun q : RieszChaos.Phase × RieszChaos.Phase => Q q.1 q.2) :=
    hQ.differentiable (by norm_num)
  have hdc : Continuous (fun q : RieszChaos.Phase × RieszChaos.Phase =>
      fderiv ℝ (fun r : RieszChaos.Phase × RieszChaos.Phase => Q r.1 r.2) q) :=
    hQ.continuous_fderiv (by norm_num)
  obtain ⟨hIc, hIs, hIint⟩ := zsp11_I_contDiff hφc hφ0 hφ1 hφR hQ hQi
  have hsl : HasFDerivAt (fun v' : Pos => ((x, v') : RieszChaos.Phase))
      (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    hasFDerivAt_prodMk_right x v
  have hcomp : HasFDerivAt (fun v' : Pos => zsp11_I μ φ Q (x, v'))
      ((∫ u, zsp11_L φ Q (x, v) u ∂μ).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    (hIs (x, v)).comp v hsl
  -- the velocity derivative of the slice `u ↦ Q((x,·),u)`
  set F' : RieszChaos.Phase → (Pos →L[ℝ] ℝ) := fun u =>
    fderiv ℝ (fun v' : Pos => Q (x, v') u) v with hF'
  have hFslice : ∀ u, ‖F' u‖ = ‖RieszChaos.Proofs.beG Q (x, v) u‖ := by
    intro u
    show ‖fderiv ℝ (fun v' : Pos => Q (x, v') u) v‖ = _
    rw [← zsp11_norm_gradient]
    rfl
  have hFc : Continuous F' := by
    have e : F' = fun u : RieszChaos.Phase =>
        (fderiv ℝ (fun q : RieszChaos.Phase × RieszChaos.Phase => Q q.1 q.2) ((x, v), u)).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) := by
      funext u
      exact RieszChaos.Proofs.be_fderiv_slice2 hPd x v u
    rw [e]
    exact (hdc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hFint : Integrable F' μ := by
    refine Integrable.mono' (ha.const_mul (W * G (x, v) ^ (-p))) hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [hFslice]
    calc ‖RieszChaos.Proofs.beG Q (x, v) u‖ ≤ W * G (x, v) ^ (-p) * a u := hgb (x, v) u
      _ = W * G (x, v) ^ (-p) * a u := rfl
  -- the derivative as a CLM-valued integral
  have hkey : (∫ u, zsp11_L φ Q (x, v) u ∂μ).comp (ContinuousLinearMap.inr ℝ Pos Pos) =
      ∫ u, φ u • F' u ∂μ := by
    ext w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply (hIint (x, v)) _]
    have hφF : Integrable (fun u => φ u • F' u) μ := by
      refine Integrable.mono' (hFint.norm) ?_ (Filter.Eventually.of_forall fun u => ?_)
      · exact (hφc.aestronglyMeasurable.smul hFc.aestronglyMeasurable)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 u)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 u)
    rw [ContinuousLinearMap.integral_apply hφF w]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have h1 : F' u w = fderiv ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2)
        ((x, v), u) (((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) w) :=
      congrArg (fun L : Pos →L[ℝ] ℝ => L w) (RieszChaos.Proofs.be_fderiv_slice2 hPd x v u)
    dsimp only
    rw [show (φ u • F' u) w = φ u * F' u w from rfl, h1]
    rfl
  rw [hcomp.fderiv, hkey]
  -- centring of the velocity derivative
  have hcen : ∫ u, F' u ∂μ = 0 :=
    zsp11_fderiv_cent_loc (μ := μ) (Q := Q) (G := G) (a := a) (W := W) (p := p) hp hW ha0
      hQ hQi hcent hG ha hgb (x, v) hG0
  have hsplit : (fun u => φ u • F' u) = fun u => F' u - (1 - φ u) • F' u := by
    funext u
    module
  have hint1 : Integrable (fun u => (1 - φ u) • F' u) μ := by
    refine Integrable.mono' (hFint.norm) ?_ (Filter.Eventually.of_forall fun u => ?_)
    · exact ((continuous_const.sub hφc).aestronglyMeasurable.smul hFc.aestronglyMeasurable)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hφ1 u])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hφ0 u])
  rw [hsplit, integral_sub hFint hint1, hcen, zero_sub, norm_neg]
  -- bound of the small remainder
  have hbd : ‖∫ u, (1 - φ u) • F' u ∂μ‖ ≤ W * G (x, v) ^ (-p) * ∫ u, (1 - φ u) * a u ∂μ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ u, ‖(1 - φ u) • F' u‖ ≤ (W * G (x, v) ^ (-p)) * ((1 - φ u) * a u) := by
      intro u
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hφ1 u]), hFslice]
      have h1 := hgb (x, v) u
      have h0 : 0 ≤ 1 - φ u := by linarith [hφ1 u]
      calc (1 - φ u) * ‖RieszChaos.Proofs.beG Q (x, v) u‖
          ≤ (1 - φ u) * (W * G (x, v) ^ (-p) * a u) := mul_le_mul_of_nonneg_left h1 h0
        _ = (W * G (x, v) ^ (-p)) * ((1 - φ u) * a u) := by ring
    have hdom0 : Integrable (fun u => (1 - φ u) * a u) μ := by
      refine Integrable.mono' ha ((continuous_const.sub hφc).aestronglyMeasurable.mul
        ha.aestronglyMeasurable) (Filter.Eventually.of_forall fun u => ?_)
      have h0 : 0 ≤ 1 - φ u := by linarith [hφ1 u]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (ha0 u))]
      exact mul_le_of_le_one_left (ha0 u) (by linarith [hφ0 u])
    have hdom : Integrable (fun u => (W * G (x, v) ^ (-p)) * ((1 - φ u) * a u)) μ :=
      hdom0.const_mul _
    calc ∫ u, ‖(1 - φ u) • F' u‖ ∂μ ≤ ∫ u, (W * G (x, v) ^ (-p)) * ((1 - φ u) * a u) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => norm_nonneg _) hdom
            (Filter.Eventually.of_forall hpt)
      _ = W * G (x, v) ^ (-p) * ∫ u, (1 - φ u) * a u ∂μ := integral_const_mul _ _
  exact hbd

end RieszChaos.ProofsB
