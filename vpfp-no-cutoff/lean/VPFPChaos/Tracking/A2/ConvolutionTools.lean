module

public import VPFPChaos.Tracking.A2.GradConv
public import VPFPChaos.Tracking.A2.L2Norm
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A2: tools for the `L²` second Riesz estimate

Parametric differentiation of compactly supported convolutions, decay estimates for the
mollified field, and local integrability of the Coulomb kernel.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Differentiation under the integral of a convolution with a compactly supported kernel. -/
lemma trkA2_hasFDerivAt_param_conv {f g : Pos → ℝ} (hf : ContDiff ℝ 1 f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) (x : Pos) :
    HasFDerivAt (fun y : Pos => ∫ z : Pos, g z * f (y - z))
      (∫ z : Pos, g z • fderiv ℝ f (x - z)) x := by
  -- A compact set containing all `y - z` with `y` near `x` and `z` in `tsupport g`.
  let K : Set Pos := (fun p : Pos × Pos => p.1 - p.2) '' (closedBall x 1 ×ˢ tsupport g)
  have hK : IsCompact K :=
    ((isCompact_closedBall x 1).prod hgs.isCompact).image
      (continuous_fst.sub continuous_snd)
  have hfderiv_cont : Continuous (fun w : Pos => fderiv ℝ f w) :=
    hf.continuous_fderiv (by norm_num)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  set C : ℝ := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ w ∈ K, ‖fderiv ℝ f w‖ ≤ C := fun w hw =>
    (hC₀ w hw).trans (le_max_left _ _)
  -- Bounds and integrability.
  let F : Pos → Pos → ℝ := fun y z => g z * f (y - z)
  let F' : Pos → Pos → Pos →L[ℝ] ℝ := fun y z => g z • fderiv ℝ f (y - z)
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) volume := by
    filter_upwards with y
    exact (hgc.mul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F x) volume := by
    have hcont : Continuous (F x) :=
      hgc.mul (hf.continuous.comp (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (F x) := by
      refine HasCompactSupport.of_support_subset_isCompact hgs.isCompact ?_
      intro z hz
      exact subset_closure (fun h0 => hz (by simp [F, h0]))
    exact hcont.integrable_of_hasCompactSupport hcs
  have hF'_meas : AEStronglyMeasurable (F' x) volume := by
    have hcont : Continuous (F' x) :=
      hgc.smul (hfderiv_cont.comp (continuous_const.sub continuous_id))
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂(volume : Measure Pos), ∀ y ∈ ball x 1, ‖F' y z‖ ≤ C * ‖g z‖ := by
    filter_upwards with z y hy
    by_cases hz : z ∈ tsupport g
    · have hmem : y - z ∈ K := ⟨(y, z), ⟨ball_subset_closedBall hy, hz⟩, rfl⟩
      rw [show F' y z = g z • fderiv ℝ f (y - z) from rfl, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC (y - z) hmem) (norm_nonneg _)
    · have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [F', hgz]
  have hbound_int : Integrable (fun z : Pos => C * ‖g z‖) volume := by
    have hcs : HasCompactSupport (fun z : Pos => ‖g z‖) :=
      hgs.comp_left (g := norm) (by simp)
    exact (hgc.norm.integrable_of_hasCompactSupport hcs).const_mul C
  have h_diff : ∀ᵐ z ∂(volume : Measure Pos), ∀ y ∈ ball x 1,
      HasFDerivAt (F · z) (F' y z) y := by
    filter_upwards with z y _
    have hfy : HasFDerivAt (fun u : Pos => f (u - z)) (fderiv ℝ f (y - z)) y := by
      have hd : DifferentiableAt ℝ f (y - z) :=
        (hf.differentiable one_ne_zero) (y - z)
      exact hd.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)
    have hmul := hfy.const_mul (g z)
    simpa [F, F', smul_eq_mul] using hmul
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Pos)) (F := F) (F' := F')
    (bound := fun z => C * ‖g z‖) (x₀ := x) (s := ball x 1)
    (ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  exact hmain

/-- The Coulomb kernel `kC` is locally integrable on `ℝ³`. -/
lemma trkA2_kC_locallyIntegrable : LocallyIntegrable kC (volume : Measure Pos) := by
  have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  refine MeasureTheory.locallyIntegrable_of_norm_le_rpow (μ := (volume : Measure Pos))
    (f := kC) (C := 1) (α := 2) ?_ ?_ ?_ ?_
  · rw [hfin]; norm_num
  · rw [hfin]; norm_num
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [trkA2_kC_norm, one_mul]
  · have h : AEStronglyMeasurable (fun x : Pos => CoulombCutoff.coulombKernel 1 x)
        (volume : Measure Pos) :=
      (measurable_coulombKernel 1).aestronglyMeasurable
    have hk : AEStronglyMeasurable kC (volume : Measure Pos) := by
      have hEq : kC = fun x : Pos => CoulombCutoff.coulombKernel 1 x := by
        funext x
        exact (trkA2_coulombKernel_one x).symm
      rw [hEq]
      exact h
    exact hk

/-- The mollified Coulomb field `K_a` is smooth. -/
lemma trkA2_K_contDiff {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (trkA2_K φ a) := by
  have hEq : trkA2_K φ a =
      MeasureTheory.convolution (trkA2_phiA φ a) kC
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure Pos) := by
    funext x
    unfold trkA2_K CoulombCutoff.kernelConv
    rw [MeasureTheory.convolution_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [trkA2_coulombKernel_one]
  rw [hEq]
  exact HasCompactSupport.contDiff_convolution_left
    (f := trkA2_phiA φ a) (g := kC) (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := (volume : Measure Pos))
    (trkA2_phiA_hasCompactSupport hφ ha) (trkA2_phiA_contDiff hφ a)
    trkA2_kC_locallyIntegrable

/-- Decay of the mollified Coulomb field outside its support ball. -/
lemma trkA2_K_decay {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : a ≤ ‖x‖) :
    ‖trkA2_K φ a x‖ ≤ 4 * ‖x‖ ^ (-(2 : ℝ)) := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le ha hx
  have hρ : A1.trkA1_RadialDensity (trkA2_phiA φ a) (a / 2) :=
    trkA2_phiA_radialDensity hφ ha
  -- the representation as an integral
  have hKrepr : trkA2_K φ a x =
      ∫ y : Pos, trkA2_phiA φ a y • kC (x - y) := by
    unfold trkA2_K CoulombCutoff.kernelConv
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [trkA2_coulombKernel_one]
  have hnorm_le : ‖trkA2_K φ a x‖ ≤
      ∫ y : Pos, ‖trkA2_phiA φ a y • kC (x - y)‖ := by
    rw [hKrepr]
    exact norm_integral_le_integral_norm _
  have hpoint : ∀ y : Pos, ‖trkA2_phiA φ a y • kC (x - y)‖ ≤
      trkA2_phiA φ a y * (4 * ‖x‖ ^ (-(2 : ℝ))) := by
    intro y
    by_cases hy : trkA2_phiA φ a y = 0
    · simp [hy]
    · have hle : ‖y‖ ≤ a / 2 := by
        have hmem := trkA2_phiA_support_subset hφ ha (Function.mem_support.mpr hy)
        simpa [mem_closedBall, dist_zero_right] using hmem
      have hdist : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
            _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        linarith
      have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hdist
      have hk : ‖kC (x - y)‖ = ‖x - y‖ ^ (-(2 : ℝ)) := trkA2_kC_norm _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trkA2_phiA_nonneg hφ ha.le y), hk]
      refine mul_le_mul_of_nonneg_left ?_ (trkA2_phiA_nonneg hφ ha.le y)
      have hdist2 : ‖x - y‖ ^ (-(2 : ℝ)) ≤ (‖x‖ / 2) ^ (-(2 : ℝ)) := by
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by norm_num)
      have hhalf : (‖x‖ / 2) ^ (-(2 : ℝ)) = 4 * ‖x‖ ^ (-(2 : ℝ)) := by
        rw [Real.div_rpow (le_of_lt hxpos) (by norm_num)]
        have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = (4 : ℝ)⁻¹ := by
          rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          norm_num
        rw [h2]
        field_simp
      rw [hhalf] at hdist2
      exact hdist2
  have hint_rhs : Integrable (fun y : Pos =>
      trkA2_phiA φ a y * (4 * ‖x‖ ^ (-(2 : ℝ)))) volume :=
    (hρ.integrable).mul_const _
  have hint_lhs : Integrable (fun y : Pos =>
      ‖trkA2_phiA φ a y • kC (x - y)‖) volume := by
    refine hint_rhs.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hmeas : Measurable (fun y : Pos => ‖trkA2_phiA φ a y • kC (x - y)‖) := by
        have h1 : StronglyMeasurable (trkA2_phiA φ a) :=
          (trkA2_phiA_contDiff hφ a).continuous.stronglyMeasurable
        have h2 : Measurable (fun y : Pos => kC (x - y)) := by
          have := trkA2_kC_locallyIntegrable
          have hk : Measurable kC := by
            have h := measurable_coulombKernel 1
            convert h using 1
            funext z
            exact (trkA2_coulombKernel_one z).symm
          exact hk.comp (measurable_const.sub measurable_id)
        have hnorm_eq : (fun y : Pos => ‖trkA2_phiA φ a y • kC (x - y)‖) =
            fun y => ‖trkA2_phiA φ a y‖ * ‖kC (x - y)‖ := by
          funext y
          exact norm_smul _ _
        rw [hnorm_eq]
        exact h1.measurable.norm.mul h2.norm
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hpoint y
  calc ‖trkA2_K φ a x‖ ≤ ∫ y, ‖trkA2_phiA φ a y • kC (x - y)‖ := hnorm_le
    _ ≤ ∫ y, trkA2_phiA φ a y * (4 * ‖x‖ ^ (-(2 : ℝ))) :=
        integral_mono hint_lhs hint_rhs hpoint
    _ = (∫ y, trkA2_phiA φ a y) * (4 * ‖x‖ ^ (-(2 : ℝ))) := by
        rw [integral_mul_const]
    _ = 4 * ‖x‖ ^ (-(2 : ℝ)) := by rw [hρ.mass]; ring

end VPFPChaos.Tracking.A2
