module

public import VPFPChaos.Tracking.A2.WeakBadDilation

/-!
# A2: the `L¹` tail estimate for the bad part of the dyadic decomposition

For one bad field `b_c` we integrate the pointwise kernel-difference bound over the
complement of the dilated ball around the cube, using Fubini for the nonnegative
integrand.  Summing over the maximal good cubes gives the bad-part estimate
`∫_{Eᶜ} ‖DK_a * b_N‖ ≤ 2 C_T ∫_U ‖Q‖`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Pointwise kernel-difference bound for one bad field on any `y`. -/
lemma trkA2_DKQ_bField_norm_le_tail {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos} (hQm : Measurable Q)
    (hQint : Integrable Q (volume : Measure Pos)) (c : trkA2_Cube N) (y : Pos) :
    ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖ ≤
      ∫ z in c.set M,
        ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - trkA2_cubeCorner M c)‖ *
          ‖trkA2_bField M lam Q c z‖ := by
  set b := trkA2_bField M lam Q c with hbdef
  set r := trkA2_cubeCorner M c with hrdef
  have hb_int : Integrable b (volume : Measure Pos) :=
    trkA2_bField_integrable_of_integrable hM hQm hQint c
  have hbmeas : Measurable b := trkA2_bField_measurable hQm c
  obtain ⟨Ck, hCk0, hCk⟩ := trkA2_DKernelCLM_bound_global hφ ha
  have hKdiff_meas : AEStronglyMeasurable
      (fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z) -
        trkA2_DKernelCLM φ a (y - r)‖) (volume : Measure Pos) := by
    have hcont : Continuous (fun z : Pos => trkA2_DKernelCLM φ a (y - z)) :=
      (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_const.sub continuous_id)
    exact (hcont.sub continuous_const).norm.measurable.aestronglyMeasurable
  have hRHS_int : Integrable
      (fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z) -
        trkA2_DKernelCLM φ a (y - r)‖ * ‖b z‖) (volume : Measure Pos) := by
    refine (hb_int.norm.const_mul (2 * Ck)).mono' (hKdiff_meas.mul hbmeas.norm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    have hle : ‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)‖ ≤ 2 * Ck := by
      calc ‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)‖
          ≤ ‖trkA2_DKernelCLM φ a (y - z)‖ + ‖trkA2_DKernelCLM φ a (y - r)‖ := norm_sub_le _ _
        _ ≤ Ck + Ck := add_le_add (hCk (y - z)) (hCk (y - r))
        _ = 2 * Ck := by ring
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg (b z))
  have hLHS_int : Integrable
      (fun z : Pos => (trkA2_DKernelCLM φ a (y - z) -
        trkA2_DKernelCLM φ a (y - r)) (b z)) (volume : Measure Pos) := by
    have hglob1 : Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - z) (b z))
        (volume : Measure Pos) :=
      trkA2_DKQ_integrand_integrable_L1 hφ ha hbmeas hb_int y
    have hconst_meas : AEStronglyMeasurable
        (fun z : Pos => trkA2_DKernelCLM φ a (y - r) (b z)) (volume : Measure Pos) := by
      have hcont : Continuous (fun v : Pos => trkA2_DKernelCLM φ a (y - r) v) :=
        (trkA2_DKernelCLM φ a (y - r)).continuous
      exact (hcont.measurable.comp hbmeas).aestronglyMeasurable
    have hconst_int : Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - r) (b z))
        (volume : Measure Pos) := by
      refine (hb_int.norm.const_mul Ck).mono' hconst_meas (Filter.Eventually.of_forall fun z => ?_)
      calc ‖trkA2_DKernelCLM φ a (y - r) (b z)‖
          ≤ ‖trkA2_DKernelCLM φ a (y - r)‖ * ‖b z‖ :=
            (trkA2_DKernelCLM φ a (y - r)).le_opNorm (b z)
        _ ≤ Ck * ‖b z‖ := mul_le_mul_of_nonneg_right (hCk (y - r)) (norm_nonneg _)
    refine (hglob1.sub hconst_int).congr (Filter.Eventually.of_forall fun z => ?_)
    simp
  rw [trkA2_DKQ_bField_eq_diff hφ ha hM hQm hQint c y]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hLHS_norm_meas : AEStronglyMeasurable
      (fun z : Pos => ‖(trkA2_DKernelCLM φ a (y - z) -
        trkA2_DKernelCLM φ a (y - r)) (b z)‖) (volume : Measure Pos) :=
    hLHS_int.norm.aestronglyMeasurable
  refine setIntegral_mono_on hLHS_int.norm.integrableOn hRHS_int.integrableOn
    (trkA2_Cube_measurable M c) ?_
  intro z _
  exact (trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)).le_opNorm (b z)

/-- Single-cube `L¹` tail estimate in `lintegral` form. -/
lemma trkA2_bField_lintegral_tail_le {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {M N : ℕ} (hM : 0 < M) {lam : ℝ} {Q : Pos → Pos} (hQm : Measurable Q)
    (hQint : Integrable Q (volume : Measure Pos)) (c : trkA2_Cube N) {CT : ℝ}
    (hint : ∀ z ∈ c.set M,
      IntegrableOn (fun y : Pos =>
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - trkA2_cubeCorner M c)‖)
        (closedBall (trkA2_cubeCorner M c) (64 * trkA2_cubeSide M c.level))ᶜ
        (volume : Measure Pos))
    (hbound : ∀ z ∈ c.set M,
      (∫ y in (closedBall (trkA2_cubeCorner M c)
          (64 * trkA2_cubeSide M c.level))ᶜ,
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - trkA2_cubeCorner M c)‖ ∂(volume : Measure Pos)) ≤ CT) :
    ∫⁻ y in (closedBall (trkA2_cubeCorner M c)
        (64 * trkA2_cubeSide M c.level))ᶜ,
        ENNReal.ofReal ‖trkA2_DKQ φ a (trkA2_bField M lam Q c) y‖
      ≤ ENNReal.ofReal CT *
          ∫⁻ z in c.set M, ENNReal.ofReal ‖trkA2_bField M lam Q c z‖ := by
  set b := trkA2_bField M lam Q c with hbdef
  set r := trkA2_cubeCorner M c with hrdef
  set Bc := c.set M with hBc
  set bl := closedBall (trkA2_cubeCorner M c) (64 * trkA2_cubeSide M c.level) with hbldef
  have hb_int : Integrable b (volume : Measure Pos) :=
    trkA2_bField_integrable_of_integrable hM hQm hQint c
  have hbmeas : Measurable b := trkA2_bField_measurable hQm c
  obtain ⟨Ck, hCk0, hCk⟩ := trkA2_DKernelCLM_bound_global hφ ha
  -- pointwise bound in `lintegral` form for `y ∈ blᶜ`
  have hpoint : ∀ y : Pos, y ∈ blᶜ →
      ENNReal.ofReal ‖trkA2_DKQ φ a b y‖ ≤
        ∫⁻ z in Bc, ENNReal.ofReal
          (‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)‖ * ‖b z‖) := by
    intro y _
    have hpt := trkA2_DKQ_bField_norm_le_tail (lam := lam) hφ ha hM hQm hQint c y
    simp only [← hbdef] at hpt
    -- rewrite the right-hand real integral as a `lintegral`
    have hRHS_int : Integrable
        (fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - r)‖ * ‖b z‖) (volume : Measure Pos) := by
      have hKdiff_meas : AEStronglyMeasurable
          (fun z : Pos => ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - r)‖) (volume : Measure Pos) := by
        have hcont : Continuous (fun z : Pos => trkA2_DKernelCLM φ a (y - z)) :=
          (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_const.sub continuous_id)
        exact (hcont.sub continuous_const).norm.measurable.aestronglyMeasurable
      refine (hb_int.norm.const_mul (2 * Ck)).mono'
        (hKdiff_meas.mul hbmeas.norm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => ?_)
      have hle : ‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)‖ ≤ 2 * Ck := by
        calc ‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)‖
            ≤ ‖trkA2_DKernelCLM φ a (y - z)‖ + ‖trkA2_DKernelCLM φ a (y - r)‖ := norm_sub_le _ _
          _ ≤ Ck + Ck := add_le_add (hCk (y - z)) (hCk (y - r))
          _ = 2 * Ck := by ring
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg (b z))
    have hconv : ENNReal.ofReal (∫ z in Bc,
        ‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)‖ * ‖b z‖) =
        ∫⁻ z in Bc, ENNReal.ofReal
          (‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - r)‖ * ‖b z‖) :=
      ofReal_integral_eq_lintegral_ofReal hRHS_int.integrableOn
        (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [← hconv]
    exact ENNReal.ofReal_le_ofReal hpt
  -- apply Tonelli on the product of the two restricted measures
  set f : Pos → Pos → ENNReal := fun y z =>
    ENNReal.ofReal (‖trkA2_DKernelCLM φ a (y - z) -
      trkA2_DKernelCLM φ a (y - r)‖ * ‖b z‖) with hfdef
  have hmeas_f : AEMeasurable (Function.uncurry f)
      ((volume.restrict blᶜ).prod (volume.restrict Bc)) := by
    have hcont : Continuous (fun p : Pos × Pos =>
        ‖trkA2_DKernelCLM φ a (p.1 - p.2) -
          trkA2_DKernelCLM φ a (p.1 - r)‖) := by
      have h1 : Continuous (fun p : Pos × Pos => trkA2_DKernelCLM φ a (p.1 - p.2)) :=
        (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_fst.sub continuous_snd)
      have h2 : Continuous (fun p : Pos × Pos => trkA2_DKernelCLM φ a (p.1 - r)) :=
        (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_fst.sub continuous_const)
      exact (h1.sub h2).norm
    have hbcomp : Measurable (fun p : Pos × Pos => ‖b p.2‖) :=
      hbmeas.norm.comp measurable_snd
    have hprod : Measurable (fun p : Pos × Pos =>
        ‖trkA2_DKernelCLM φ a (p.1 - p.2) -
          trkA2_DKernelCLM φ a (p.1 - r)‖ * ‖b p.2‖) :=
      hcont.measurable.mul hbcomp
    have hENN : Measurable (fun p : Pos × Pos =>
        ENNReal.ofReal (‖trkA2_DKernelCLM φ a (p.1 - p.2) -
          trkA2_DKernelCLM φ a (p.1 - r)‖ * ‖b p.2‖)) :=
      ENNReal.measurable_ofReal.comp hprod
    exact hENN.aemeasurable.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  -- bound the inner `y`-integral for `z ∈ Bc`
  have hz_bound : ∀ z : Pos, z ∈ Bc →
      ∫⁻ y in blᶜ, f y z ≤ ENNReal.ofReal CT * ENNReal.ofReal ‖b z‖ := by
    intro z hz
    have hmeas_y : AEMeasurable (fun y : Pos =>
        ENNReal.ofReal (‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - r)‖)) (volume.restrict blᶜ) := by
      have hcont : Continuous (fun y : Pos => trkA2_DKernelCLM φ a (y - z)) :=
        (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_id.sub continuous_const)
      have hcont2 : Continuous (fun y : Pos => trkA2_DKernelCLM φ a (y - r)) :=
        (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_id.sub continuous_const)
      exact ((ENNReal.measurable_ofReal.comp (hcont.sub hcont2).norm.measurable)).aemeasurable
    have hmul : (∫⁻ y in blᶜ, f y z) =
        (∫⁻ y in blᶜ, ENNReal.ofReal (‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - r)‖)) * ENNReal.ofReal ‖b z‖ := by
      have hfun : (fun y : Pos => f y z) = fun y : Pos =>
          ENNReal.ofReal (‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - r)‖) * ENNReal.ofReal ‖b z‖ := by
        funext y
        dsimp only [f]
        rw [ENNReal.ofReal_mul (norm_nonneg _)]
      rw [hfun, lintegral_mul_const'' _ hmeas_y]
    rw [hmul]
    have hconv_y : (∫⁻ y in blᶜ, ENNReal.ofReal (‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - r)‖)) =
        ENNReal.ofReal (∫ y in blᶜ,
          ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - r)‖ ∂(volume : Measure Pos)) :=
      (ofReal_integral_eq_lintegral_ofReal (hint z hz)
        (Filter.Eventually.of_forall fun y => norm_nonneg _)).symm
    rw [hconv_y]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hbound z hz)) (by positivity)
  -- integrate over `z ∈ Bc`
  have hz_bound_all : ∀ z : Pos,
      ∫⁻ y in blᶜ, f y z ≤ ENNReal.ofReal CT * ENNReal.ofReal ‖b z‖ := by
    intro z
    by_cases hz : z ∈ Bc
    · exact hz_bound z hz
    · have hb0 : b z = 0 := by
        rw [hbdef]
        exact trkA2_bField_eq_zero_of_notMem hz
      simp [f, hb0]
  calc ∫⁻ y in blᶜ, ENNReal.ofReal ‖trkA2_DKQ φ a b y‖
      ≤ ∫⁻ y in blᶜ, ∫⁻ z in Bc, f y z := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with y hy
        exact hpoint y hy
    _ = ∫⁻ z in Bc, ∫⁻ y in blᶜ, f y z := by
        exact lintegral_lintegral_swap (μ := volume.restrict blᶜ)
          (ν := volume.restrict Bc) hmeas_f
    _ ≤ ∫⁻ z in Bc, ENNReal.ofReal CT * ENNReal.ofReal ‖b z‖ :=
        lintegral_mono fun z => hz_bound_all z
    _ = ENNReal.ofReal CT * ∫⁻ z in Bc, ENNReal.ofReal ‖b z‖ := by
        exact lintegral_const_mul'' _
          (ENNReal.measurable_ofReal.comp hbmeas.norm).aemeasurable

end VPFPChaos.Tracking.A2
