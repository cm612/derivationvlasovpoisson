module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Sup
public import RieszChaos.ProofsB.ZeroSub.Zsp11Phi
public import RieszChaos.Proofs.BeApplyCent

/-!
# zsp_11: velocity slice of the cutoff-weighted integral `I`

For `I(z) = ∫ φ(u) Q(z,u) dμ(u)` (with bounded support of `φ`), the velocity derivative
`v ↦ I(x,v)` satisfies `‖∇_v I(x,v)‖ ≤ W a(x,v) Ca` when `‖beG Q z u‖ ≤ W a(z) a(u)`.
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace RieszChaos.ProofsB

variable {μ : Measure RieszChaos.Phase}

/-- The derivative kernel of `z ↦ φ(u) Q(z,u)` from `zsp11_I_contDiff`. -/
noncomputable abbrev zsp11_L (φ : RieszChaos.Phase → ℝ)
    (Q : RieszChaos.Phase → RieszChaos.Phase → ℝ) (z u : RieszChaos.Phase) :
    RieszChaos.Phase →L[ℝ] ℝ :=
  φ u • (fderiv ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) (z, u)).comp
    ((ContinuousLinearMap.id ℝ RieszChaos.Phase).prod 0)

theorem zsp11_Ia_slice_bound [IsProbabilityMeasure μ] {φ a : RieszChaos.Phase → ℝ}
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {W Ca R : ℝ}
    (hφc : Continuous φ) (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    (hφR : ∀ u, φ u ≠ 0 → ‖u‖ ≤ R)
    (hQ : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ)
    (hW : 0 ≤ W) (ha0 : ∀ u, 0 ≤ a u) (hai : Integrable a μ) (hCa : ∫ u, a u ∂μ ≤ Ca)
    (hgb : ∀ z u, ‖RieszChaos.Proofs.beG Q z u‖ ≤ W * a z * a u)
    (x v : Pos) :
    ‖fderiv ℝ (fun v' : Pos => zsp11_I μ φ Q (x, v')) v‖ ≤ W * a (x, v) * Ca := by
  obtain ⟨hIc, hIs, hIint⟩ := zsp11_I_contDiff hφc hφ0 hφ1 hφR hQ hQi
  have hsl : HasFDerivAt (fun v' : Pos => ((x, v') : RieszChaos.Phase))
      (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    hasFDerivAt_prodMk_right x v
  have hcomp : HasFDerivAt (fun v' : Pos => zsp11_I μ φ Q (x, v'))
      ((∫ u, zsp11_L φ Q (x, v) u ∂μ).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    (hIs (x, v)).comp v hsl
  rw [hcomp.fderiv]
  have ha0' : 0 ≤ a (x, v) := ha0 _
  have hCa0 : 0 ≤ Ca := le_trans (integral_nonneg ha0) hCa
  have hM : 0 ≤ W * a (x, v) * Ca := mul_nonneg (mul_nonneg hW ha0') hCa0
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun w => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.integral_apply (hIint (x, v)) _]
  -- pointwise bound of the integrand
  have hpt : ∀ u, ‖zsp11_L φ Q (x, v) u (ContinuousLinearMap.inr ℝ Pos Pos w)‖ ≤
      (W * a (x, v) * ‖w‖) * a u := by
    intro u
    have hslice : fderiv ℝ (fun v' : Pos => Q (x, v') u) v =
        (fderiv ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) ((x, v), u)).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) :=
      RieszChaos.Proofs.be_fderiv_slice2 (P := fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2)
        (hQ.differentiable (by norm_num)) x v u
    have hval : zsp11_L φ Q (x, v) u (ContinuousLinearMap.inr ℝ Pos Pos w) =
        φ u • fderiv ℝ (fun v' : Pos => Q (x, v') u) v w := by
      rw [hslice]
      simp [zsp11_L]
    rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 u)]
    have hg : ‖fderiv ℝ (fun v' : Pos => Q (x, v') u) v w‖ ≤
        ‖RieszChaos.Proofs.beG Q (x, v) u‖ * ‖w‖ := by
      have h1 : ‖fderiv ℝ (fun v' : Pos => Q (x, v') u) v‖ =
          ‖gradient (fun v' : Pos => Q (x, v') u) v‖ := (zsp11_norm_gradient _ _).symm
      have h2 : RieszChaos.Proofs.beG Q (x, v) u =
          gradient (fun v' : Pos => Q (x, v') u) v := rfl
      rw [h2]
      calc ‖fderiv ℝ (fun v' : Pos => Q (x, v') u) v w‖
          ≤ ‖fderiv ℝ (fun v' : Pos => Q (x, v') u) v‖ * ‖w‖ :=
            (fderiv ℝ (fun v' : Pos => Q (x, v') u) v).le_opNorm w
        _ = ‖gradient (fun v' : Pos => Q (x, v') u) v‖ * ‖w‖ := by rw [h1]
    calc φ u * ‖fderiv ℝ (fun v' : Pos => Q (x, v') u) v w‖
        ≤ 1 * (‖RieszChaos.Proofs.beG Q (x, v) u‖ * ‖w‖) :=
          mul_le_mul (hφ1 u) hg (norm_nonneg _) zero_le_one
      _ = ‖RieszChaos.Proofs.beG Q (x, v) u‖ * ‖w‖ := one_mul _
      _ ≤ (W * a (x, v) * a u) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hgb (x, v) u) (norm_nonneg _)
      _ = (W * a (x, v) * ‖w‖) * a u := by ring
  have hdom : Integrable (fun u => (W * a (x, v) * ‖w‖) * a u) μ := hai.const_mul _
  have hmeasL : Continuous fun u => zsp11_L φ Q (x, v) u (ContinuousLinearMap.inr ℝ Pos Pos w) := by
    have hc : Continuous fun u => fderiv ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) ((x, v), u) :=
      (hQ.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)
    have hk : Continuous fun u => (fderiv ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) ((x, v), u))
        ((ContinuousLinearMap.inr ℝ Pos Pos w, (0 : RieszChaos.Phase))) :=
      hc.clm_apply continuous_const
    have hfun : (fun u => zsp11_L φ Q (x, v) u (ContinuousLinearMap.inr ℝ Pos Pos w)) =
        fun u => φ u • (fderiv ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) ((x, v), u))
          ((ContinuousLinearMap.inr ℝ Pos Pos w, (0 : RieszChaos.Phase))) := by
      funext u
      simp [zsp11_L]
    rw [hfun]
    exact hφc.smul hk
  have hint : Integrable (fun u => zsp11_L φ Q (x, v) u (ContinuousLinearMap.inr ℝ Pos Pos w)) μ :=
    Integrable.mono' hdom hmeasL.aestronglyMeasurable (Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using hpt u)
  calc ‖∫ u, zsp11_L φ Q (x, v) u (ContinuousLinearMap.inr ℝ Pos Pos w) ∂μ‖
      ≤ ∫ u, ‖zsp11_L φ Q (x, v) u (ContinuousLinearMap.inr ℝ Pos Pos w)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u, (W * a (x, v) * ‖w‖) * a u ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg _) hdom
          (Eventually.of_forall hpt)
    _ = (W * a (x, v) * ‖w‖) * ∫ u, a u ∂μ := integral_const_mul _ _
    _ ≤ (W * a (x, v) * ‖w‖) * Ca :=
        mul_le_mul_of_nonneg_left hCa (mul_nonneg (mul_nonneg hW ha0') (norm_nonneg _))
    _ = W * a (x, v) * Ca * ‖w‖ := by ring

end RieszChaos.ProofsB
