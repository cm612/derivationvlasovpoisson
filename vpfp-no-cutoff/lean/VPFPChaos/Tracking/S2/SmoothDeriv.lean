module

public import VPFPChaos.Tracking.S2.SmoothRemainder
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiability of the Carathéodory flow (S2)

We prove that the endpoint map of the flow is differentiable, with derivative the
variational linear map.  Continuity of that derivative and phase-volume preservation
are separate remaining steps.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal Topology
open Asymptotics
/-! ## Differentiability of the endpoint map -/

/-- Taylor remainder quotient along a family `xfun y → x`: if `‖xfun y - x‖ ≤ C ‖y‖`,
then `‖y‖⁻¹ ‖f (xfun y) - f x - f' (xfun y - x)‖ → 0`. -/
lemma trkS2_taylor_rem_ratio_tendsto
    {f : Phase → Phase} {f' : Phase →L[ℝ] Phase} {x : Phase}
    (h : HasFDerivAt f f' x)
    {xfun : Phase → Phase} {C : ℝ} (hC : 0 ≤ C)
    (hx : Tendsto xfun (𝓝 0) (𝓝 x))
    (hb : ∀ y, ‖xfun y - x‖ ≤ C * ‖y‖) :
    Tendsto (fun y : Phase => ‖y‖⁻¹ * ‖f (xfun y) - f x - f' (xfun y - x)‖)
      (𝓝 0) (𝓝 0) := by
  have ho : (fun κ : Phase => f (x + κ) - f x - f' κ) =o[𝓝 (0 : Phase)] (fun κ => κ) := by
    simpa using (hasFDerivAt_iff_isLittleO_nhds_zero.mp h)
  have hx0 : Tendsto (fun y : Phase => xfun y - x) (𝓝 0) (𝓝 0) := by
    have hc : Tendsto (fun _ : Phase => x) (𝓝 (0 : Phase)) (𝓝 x) := tendsto_const_nhds
    have h := hx.sub hc
    simpa using h
  have hcomp : (fun y : Phase => f (x + (xfun y - x)) - f x - f' (xfun y - x))
      =o[𝓝 (0 : Phase)] (fun y => xfun y - x) := ho.comp_tendsto hx0
  have hcomp' : (fun y : Phase => f (xfun y) - f x - f' (xfun y - x))
      =o[𝓝 (0 : Phase)] (fun y => xfun y - x) := by
    refine hcomp.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards with y
    have hxy : x + (xfun y - x) = xfun y := by abel
    rw [hxy]
  have hbig : (fun y : Phase => xfun y - x) =O[𝓝 (0 : Phase)] (fun y : Phase => y) :=
    isBigO_of_le' (l := 𝓝 (0 : Phase)) (c := C) (fun y => hb y)
  have hlittle : (fun y : Phase => f (xfun y) - f x - f' (xfun y - x))
      =o[𝓝 (0 : Phase)] (fun y : Phase => y) := hcomp'.trans_isBigO hbig
  have hnorm_o : (fun y : Phase => ‖f (xfun y) - f x - f' (xfun y - x)‖)
      =o[𝓝 (0 : Phase)] (fun y : Phase => ‖y‖) := hlittle.norm_norm
  have hscalar : Tendsto
      (fun y : Phase => ‖y‖⁻¹ * ‖f (xfun y) - f x - f' (xfun y - x)‖)
      (𝓝 (0 : Phase)) (𝓝 0) := by
    have := IsLittleO.tendsto_inv_smul_nhds_zero hnorm_o
    simpa [smul_eq_mul] using this
  exact hscalar

/-- The normalized integral Taylor remainder tends to zero as the initial perturbation
tends to zero. -/
lemma trkS2_remainder_ratio_tendsto
    {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (hs : 0 ≤ s) (hsT : s ≤ T)
    {γ : Phase → ℝ → Phase}
    (hγsol : ∀ z, trkS2_IsSolOn F s T (γ z))
    (hγ0 : ∀ z, γ z s = z)
    (hγmeas : ∀ z, Measurable (γ z))
    (z : Phase) :
    Tendsto (fun y : Phase => ‖y‖⁻¹ *
      ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖)
      (𝓝 0) (𝓝 0) := by
  set γ₀ : ℝ → Phase := γ z with hγ₀def
  set C : ℝ := 2 * L * Real.exp (L * (T - s)) with hCdef
  have hCnn : 0 ≤ C := by
    rw [hCdef]
    have hL := hFB.L_nonneg
    positivity
  have hmeasY : ∀ y : Phase, Measurable (fun r : ℝ =>
      ‖y‖⁻¹ * ‖trkS2_taylorRem F T γ₀ (γ (z + y)) r‖) := by
    intro y
    exact measurable_const.mul ((trkS2_taylorRem_measurable hFB hC1
      (hγmeas z) (hγmeas (z + y))).norm)
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioc s T)) (l := 𝓝 (0 : Phase))
      (F := fun (y : Phase) (r : ℝ) =>
        ‖y‖⁻¹ * ‖trkS2_taylorRem F T γ₀ (γ (z + y)) r‖)
      (f := fun _ : ℝ => (0 : ℝ))
      (bound := fun _ : ℝ => C)
      (Filter.Eventually.of_forall fun y => (hmeasY y).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1.le, hr.2⟩
        have h := trkS2_taylorRem_norm_le hFB hC1 (γ₀ := γ₀)
          (γ₁ := γ (z + y)) hrT
        have hlip := trkS2_sol_lip hFB hs (hγsol (z + y)) (hγsol z) (z + y) z
          (hγ0 (z + y)) (hγ0 z) r ⟨hr.1.le, hr.2⟩
        have hnorm : ‖(z + y) - z‖ = ‖y‖ := by simp
        rw [hnorm] at hlip
        have he : ‖trkS2_taylorRem F T γ₀ (γ (z + y)) r‖ ≤ ‖y‖ * C := by
          calc ‖trkS2_taylorRem F T γ₀ (γ (z + y)) r‖
              ≤ 2 * L * ‖γ (z + y) r - γ₀ r‖ := h
            _ ≤ 2 * L * (‖y‖ * Real.exp (L * (T - s))) :=
                mul_le_mul_of_nonneg_left hlip (by linarith [hFB.L_nonneg])
            _ = ‖y‖ * C := by rw [hCdef]; ring
        by_cases hy : ‖y‖ = 0
        · simp [hy, hCnn]
        · have hyinv : 0 ≤ ‖y‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hyinv (norm_nonneg _))]
          calc ‖y‖⁻¹ * ‖trkS2_taylorRem F T γ₀ (γ (z + y)) r‖
              ≤ ‖y‖⁻¹ * (‖y‖ * C) := mul_le_mul_of_nonneg_left he hyinv
            _ = C := by field_simp [hy])
      (by
        refine MeasureTheory.Integrable.of_bound
          (measurable_const (a := C)).aestronglyMeasurable C ?_
        filter_upwards with r
        simpa [Real.norm_eq_abs, abs_of_nonneg hCnn])
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrT : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1.le, hr.2⟩
        have hxbound : ∀ y : Phase,
            ‖γ (z + y) r - γ z r‖ ≤ Real.exp (L * (T - s)) * ‖y‖ := by
          intro y
          have hlip := trkS2_sol_lip hFB hs (hγsol (z + y)) (hγsol z) (z + y) z
            (hγ0 (z + y)) (hγ0 z) r ⟨hr.1.le, hr.2⟩
          have hnorm : ‖(z + y) - z‖ = ‖y‖ := by simp
          rw [hnorm] at hlip
          calc ‖γ (z + y) r - γ z r‖
              ≤ ‖y‖ * Real.exp (L * (T - s)) := hlip
            _ = Real.exp (L * (T - s)) * ‖y‖ := mul_comm _ _
        have hnormlim : Tendsto (fun y : Phase => ‖y‖) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_norm.tendsto (0 : Phase))
        have hElip : Tendsto (fun y : Phase => Real.exp (L * (T - s)) * ‖y‖)
            (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul hnormlim)
        have hsubnorm : Tendsto (fun y : Phase => ‖γ (z + y) r - γ z r‖)
            (𝓝 0) (𝓝 0) :=
          squeeze_zero (fun y => norm_nonneg _) (fun y => hxbound y) hElip
        have hsub : Tendsto (fun y : Phase => γ (z + y) r - γ z r) (𝓝 0) (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr hsubnorm
        have hγlim : Tendsto (fun y : Phase => γ (z + y) r) (𝓝 0) (𝓝 (γ z r)) := by
          have hc : Tendsto (fun _ : Phase => γ z r) (𝓝 (0 : Phase)) (𝓝 (γ z r)) :=
            tendsto_const_nhds
          have := hsub.add hc
          simpa using this
        have hderiv : HasFDerivAt (F r) (fderiv ℝ (F r) (γ z r)) (γ z r) :=
          ((hC1 r hrT).differentiable one_ne_zero (γ z r)).hasFDerivAt
        have hratio := trkS2_taylor_rem_ratio_tendsto hderiv
          (C := Real.exp (L * (T - s))) (Real.exp_pos _).le hγlim hxbound
        simpa [trkS2_taylorRem, trkS2_varField, hrT] using hratio)
  have hDCT0 : Tendsto (fun y : Phase =>
      ∫ r, ‖y‖⁻¹ * ‖trkS2_taylorRem F T γ₀ (γ (z + y)) r‖
        ∂(volume.restrict (Ioc s T))) (𝓝 0) (𝓝 0) := by
    simpa using hDCT
  refine hDCT0.congr' ?_
  filter_upwards with y
  rw [intervalIntegral.integral_of_le hsT, MeasureTheory.integral_const_mul]

/-- Differentiability of the endpoint map `z ↦ γ_z u` with derivative the variational
linear map. -/
theorem trkS2_hasFDerivAt_endpoint
    {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    (hs : 0 ≤ s) (hsT : s ≤ T)
    {γ : Phase → ℝ → Phase}
    (hγsol : ∀ z, trkS2_IsSolOn F s T (γ z))
    (hγ0 : ∀ z, γ z s = z)
    (hγmeas : ∀ z, Measurable (γ z))
    (z : Phase) (u : ℝ) (hu : u ∈ Icc s T) :
    HasFDerivAt (fun z' => γ z' u)
      (trkS2_varLin hFB hC1 (hγmeas z) hs hsT z u hu) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [isLittleO_iff]
  intro c hc
  have hq := trkS2_remainder_ratio_tendsto hFB hC1 hs hsT hγsol hγ0 hγmeas z
  set E : ℝ := Real.exp (L * (T - s)) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hev := Metric.tendsto_nhds.1 hq (c / E) (by positivity)
  filter_upwards [hev] with y hy
  by_cases hy0 : y = 0
  · subst hy0
    simp [map_zero]
  · have hdist : dist (‖y‖⁻¹ *
        ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖) 0 < c / E := hy
    rw [Real.dist_eq, sub_zero] at hdist
    have hq_lt : ‖y‖⁻¹ *
        ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖ < c / E :=
      (abs_lt.mp hdist).2
    have hδ_nn : 0 ≤ ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖ :=
      intervalIntegral.integral_nonneg hsT (fun _ _ => norm_nonneg _)
    have hrem := trkS2_endpoint_remainder_bound hFB hC1 hs hsT hγsol hγ0 hγmeas
      z y u hu
    have hLapp : trkS2_varLin hFB hC1 (hγmeas z) hs hsT z u hu y =
        trkS2_varSol hFB hC1 (hγmeas z) hs hsT y u := trkS2_varLin_apply _ _ _ _ _ _ _ _ _
    rw [hLapp]
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    have hδ_eq : ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖ =
        ‖y‖ * (‖y‖⁻¹ * ∫ r in s..T,
          ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hyn, one_mul]
    have hq_nonneg : 0 ≤ ‖y‖⁻¹ *
        ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖ :=
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hδ_nn
    have hbound : ‖γ (z + y) u - γ z u -
        trkS2_varSol hFB hC1 (hγmeas z) hs hsT y u‖ ≤ ‖y‖ * c := by
      calc ‖γ (z + y) u - γ z u -
            trkS2_varSol hFB hC1 (hγmeas z) hs hsT y u‖
          ≤ E * ∫ r in s..T, ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖ := hrem
        _ = E * (‖y‖ * (‖y‖⁻¹ * ∫ r in s..T,
              ‖trkS2_taylorRem F T (γ z) (γ (z + y)) r‖)) := by
            conv_lhs => rw [hδ_eq]
        _ ≤ E * (‖y‖ * (c / E)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hq_lt.le (norm_nonneg _)) hEpos.le
        _ = ‖y‖ * c := by
            field_simp [hEpos.ne']
    simpa [mul_comm] using hbound

end VPFPChaos.Tracking.S2
