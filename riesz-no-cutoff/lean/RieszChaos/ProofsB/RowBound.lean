module

public import RieszChaos.ProofsB.RowIntegrability
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Topology Set
open scoped InnerProductSpace

namespace RieszChaos.ProofsB
open RieszChaos.Proofs

theorem exists_uniform_riesz_weight_integral :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      (∫ y : Pos, ‖rieszKernel 2 (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))) ≤ C := by
  have hα : IsRieszExponent 2 := by norm_num [IsRieszExponent]
  have : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  have hfr : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hballK : IntegrableOn (rieszKernel 2) (Metric.ball (0 : Pos) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos)) (f := rieszKernel 2)
      (C := 1) (α := 2) (r := 1) ?_ ?_ ?_ ?_
    · rw [hfr]; norm_num
    · rw [hfr]; norm_num
    · refine Filter.Eventually.of_forall fun u => ?_
      simpa using pr_norm_riesz_le hα u
    · exact (pr_rieszKernel_measurable 2).aestronglyMeasurable
  have hball : IntegrableOn (fun u : Pos => ‖rieszKernel 2 u‖) (Metric.ball (0 : Pos) 1) volume :=
    hballK.norm
  let C1 : ℝ := ∫ u in Metric.ball (0 : Pos) 1, ‖rieszKernel 2 u‖
  have hC1_nonneg : 0 ≤ C1 := integral_nonneg (fun u => norm_nonneg _)
  have hw : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  let C2 : ℝ := ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ))
  have hC2_nonneg : 0 ≤ C2 := integral_nonneg (fun y => Real.rpow_nonneg (by positivity) _)
  refine ⟨C1 + C2, add_nonneg hC1_nonneg hC2_nonneg, fun x => ?_⟩
  set B : Set Pos := Metric.ball x 1 with hBdef
  have hBmeas : MeasurableSet B := measurableSet_ball
  let f : Pos → ℝ := fun y => ‖rieszKernel 2 (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))
  have hint : Integrable f volume := by
    have h0 := pr_kernel_weight_integrable hα x
    refine h0.congr (Filter.Eventually.of_forall fun y => ?_)
    show ‖rieszKernel 2 (y - x)‖ * (1 + ‖y‖) ^ (-(4 : ℝ)) =
      ‖rieszKernel 2 (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))
    rw [show x - y = -(y - x) by abel, rieszKernel_neg, norm_neg]
  have hk_on : IntegrableOn (fun y : Pos => ‖rieszKernel 2 (x - y)‖) B volume := by
    have hqI : Integrable (Set.indicator (Metric.ball (0 : Pos) 1)
        (fun u : Pos => ‖rieszKernel 2 u‖)) volume :=
      (integrable_indicator_iff measurableSet_ball).2 hball
    have hshift := hqI.comp_sub_right x
    have hEq : (fun t : Pos => Set.indicator (Metric.ball (0 : Pos) 1)
        (fun u : Pos => ‖rieszKernel 2 u‖) (t - x)) =
        Set.indicator B (fun t : Pos => ‖rieszKernel 2 (x - t)‖) := by
      funext t
      by_cases ht : t ∈ B
      · have htx : t - x ∈ Metric.ball (0 : Pos) 1 := by
          simpa [hBdef, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using ht
        rw [Set.indicator_of_mem htx, Set.indicator_of_mem ht]
        rw [show x - t = -(t - x) by abel, rieszKernel_neg, norm_neg]
      · have htx : t - x ∉ Metric.ball (0 : Pos) 1 := by
          simpa [hBdef, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using ht
        rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem ht]
    rw [hEq] at hshift
    exact (integrable_indicator_iff hBmeas).1 hshift
  have htrans : (∫ y in B, ‖rieszKernel 2 (x - y)‖) = C1 := by
    have hmp : MeasurePreserving (fun y : Pos => x - y) volume volume :=
      Measure.measurePreserving_sub_left volume x
    have emb : MeasurableEmbedding (fun y : Pos => x - y) :=
      (Homeomorph.subLeft x).measurableEmbedding
    have hpre : (fun y : Pos => x - y) ⁻¹' (Metric.ball (0 : Pos) 1) = B := by
      ext y
      simp [hBdef, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have h := hmp.setIntegral_preimage_emb emb (fun u : Pos => ‖rieszKernel 2 u‖)
      (Metric.ball (0 : Pos) 1)
    rw [hpre] at h
    simpa [C1] using h
  have hB_le : (∫ y in B, f y) ≤ C1 := by
    have hmono : (∫ y in B, f y) ≤ ∫ y in B, ‖rieszKernel 2 (x - y)‖ := by
      refine setIntegral_mono_on hint.integrableOn hk_on hBmeas ?_
      intro y hy
      have hy1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      have hwle : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
      exact mul_le_of_le_one_right (norm_nonneg _) hwle
    rw [htrans] at hmono
    exact hmono
  have hout_le : (∫ y in Bᶜ, f y) ≤ C2 := by
    have hcomp_le : (∫ y in Bᶜ, f y) ≤ ∫ y in Bᶜ, (1 + ‖y‖) ^ (-(4 : ℝ)) := by
      refine setIntegral_mono_on hint.integrableOn hw.integrableOn hBmeas.compl ?_
      intro y hy
      have hdist : 1 ≤ ‖x - y‖ := by
        have hnot : ¬ dist y x < 1 := by simpa [hBdef, Metric.mem_ball] using hy
        have hdist_eq : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
        rw [hdist_eq] at hnot
        exact le_of_not_gt hnot
      have hne : x - y ≠ 0 := by
        intro hzero
        rw [hzero, norm_zero] at hdist
        norm_num at hdist
      have hKle : ‖rieszKernel 2 (x - y)‖ ≤ 1 := by
        rw [norm_rieszKernel 2 hne]
        exact Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
      have hw0 : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      exact mul_le_of_le_one_left hw0 hKle
    have htail : (∫ y in Bᶜ, (1 + ‖y‖) ^ (-(4 : ℝ))) ≤ C2 :=
      setIntegral_le_integral hw
        (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (by positivity) _)
    exact hcomp_le.trans htail
  have hsplit := integral_add_compl hBmeas hint
  calc (∫ y : Pos, f y)
      = (∫ y in B, f y) + (∫ y in Bᶜ, f y) := hsplit.symm
    _ ≤ C1 + C2 := add_le_add hB_le hout_le


/-- Uniform bound on the weighted Riesz-kernel row integral against the
rapidly decaying density `f_t`, at fixed spatial point `x`. -/
theorem pl_riesz_row_value_bound {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      (∫ y : Phase, ‖f t y‖ * ‖rieszKernel 2 (x - position y)‖
        ∂(volume : Measure Phase)) ≤ C := by
  have hα : IsRieszExponent 2 := by norm_num [IsRieszExponent]
  obtain ⟨CD, hCD0, hCD⟩ := pl_decay_value h
  obtain ⟨Ck, hCk0, hCk⟩ := exists_uniform_riesz_weight_integral
  have : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  have hW_int : Integrable (fun u : Pos => (1 + ‖u‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  let W : Pos → ℝ := fun u => (1 + ‖u‖) ^ (-(4 : ℝ))
  let Cw : ℝ := ∫ u : Pos, W u
  have hCw0 : 0 ≤ Cw := integral_nonneg (fun u => Real.rpow_nonneg (by positivity) _)
  let K0 : ℝ := CD * 2 ^ 8
  have hK00 : 0 ≤ K0 := mul_nonneg hCD0 (by positivity)
  refine ⟨K0 * Ck * Cw, by positivity, fun t ht x => ?_⟩
  let A : Pos → ℝ := fun y1 => ‖rieszKernel 2 (x - y1)‖ * W y1
  have hA_int : Integrable A volume := by
    have h0 := pr_kernel_weight_integrable hα x
    refine h0.congr (Filter.Eventually.of_forall fun y => ?_)
    show ‖rieszKernel 2 (y - x)‖ * W y = A y
    unfold A
    rw [show x - y = -(y - x) by abel, rieszKernel_neg, norm_neg]
  have hA_bound : (∫ y1 : Pos, A y1) ≤ Ck := hCk x
  have hprod : Integrable (fun p : Pos × Pos => A p.1 * W p.2) (volume.prod volume) :=
    hA_int.mul_prod hW_int
  have hM_int : Integrable (fun y : Phase => K0 * (A y.1 * W y.2))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod (Pos) (Pos)]
    exact hprod.const_mul K0
  have hbound : ∀ y : Phase, ‖f t y‖ * ‖rieszKernel 2 (x - position y)‖ ≤
      K0 * (A y.1 * W y.2) := by
    intro y
    have hdec := hCD t ht y
    have hjb := pr_jb_pow_bound y
    have hK0n : 0 ≤ ‖rieszKernel 2 (x - position y)‖ := norm_nonneg _
    have h1 : ‖f t y‖ ≤ CD * (2 ^ 8 * (W y.1 * W y.2)) := by
      calc ‖f t y‖ ≤ CD * japaneseBracket y ^ (-(8 : ℝ)) := hdec
        _ ≤ CD * (2 ^ 8 * (W y.1 * W y.2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hCD0
            simpa [W, position, velocity] using hjb
    calc ‖f t y‖ * ‖rieszKernel 2 (x - position y)‖
        ≤ (CD * (2 ^ 8 * (W y.1 * W y.2))) * ‖rieszKernel 2 (x - position y)‖ :=
          mul_le_mul_of_nonneg_right h1 hK0n
      _ = K0 * (A y.1 * W y.2) := by
          unfold K0 A position
          ring
  have hInt_int : Integrable (fun y : Phase =>
      ‖f t y‖ * ‖rieszKernel 2 (x - position y)‖) (volume : Measure Phase) := by
    refine hM_int.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hfmeas : Measurable (fun y : Phase => f t y) := h.measurable_of_mem ht
      have hKmeas : Measurable (fun y : Phase => ‖rieszKernel 2 (x - position y)‖) :=
        ((pr_rieszKernel_measurable 2).comp
          (measurable_const.sub (continuous_fst : Continuous fun y : Phase => position y).measurable)).norm
      exact (hfmeas.norm.mul hKmeas).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hbound y
  calc (∫ y : Phase, ‖f t y‖ * ‖rieszKernel 2 (x - position y)‖
        ∂(volume : Measure Phase))
      ≤ ∫ y : Phase, K0 * (A y.1 * W y.2) ∂(volume : Measure Phase) := by
        refine integral_mono hInt_int hM_int ?_
        intro y
        exact hbound y
    _ = ∫ y : Pos, ∫ v : Pos, K0 * (A y * W v) ∂(volume : Measure Pos)
          ∂(volume : Measure Pos) := by
        rw [Measure.volume_eq_prod (Pos) (Pos)]
        exact integral_prod (fun p : Pos × Pos => K0 * (A p.1 * W p.2)) hM_int
    _ = K0 * ((∫ y : Pos, A y) * Cw) := by
        have hinner : ∀ y : Pos, (∫ v : Pos, K0 * (A y * W v) ∂(volume : Measure Pos)) =
            K0 * (A y * Cw) := by
          intro y
          rw [integral_const_mul]
          congr 1
          rw [integral_const_mul]
        simp_rw [hinner]
        rw [integral_const_mul, integral_mul_const]
    _ ≤ K0 * Ck * Cw := by
        have hCkCw : 0 ≤ Ck * Cw := mul_nonneg hCk0 hCw0
        calc K0 * ((∫ y : Pos, A y) * Cw)
            ≤ K0 * (Ck * Cw) := by
              refine mul_le_mul_of_nonneg_left ?_ hK00
              exact mul_le_mul_of_nonneg_right hA_bound hCw0
          _ = K0 * Ck * Cw := by ring


/-- Integrability of the rapidly decaying weighted Riesz-kernel row
integrand against phase-space volume. -/
theorem pl_riesz_row_value_integrable {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun y : Phase =>
      ‖f t y‖ * ‖rieszKernel 2 (x - position y)‖) (volume : Measure Phase) := by
  have hα : IsRieszExponent 2 := by norm_num [IsRieszExponent]
  obtain ⟨CD, hCD0, hCD⟩ := pl_decay_value h
  have : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  have hW_int : Integrable (fun u : Pos => (1 + ‖u‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  let W : Pos → ℝ := fun u => (1 + ‖u‖) ^ (-(4 : ℝ))
  let A : Pos → ℝ := fun y1 => ‖rieszKernel 2 (x - y1)‖ * W y1
  have hA_int : Integrable A volume := by
    have h0 := pr_kernel_weight_integrable hα x
    refine h0.congr (Filter.Eventually.of_forall fun y => ?_)
    show ‖rieszKernel 2 (y - x)‖ * W y = A y
    unfold A
    rw [show x - y = -(y - x) by abel, rieszKernel_neg, norm_neg]
  have hprod : Integrable (fun p : Pos × Pos => A p.1 * W p.2) (volume.prod volume) :=
    hA_int.mul_prod hW_int
  have hM_int : Integrable (fun y : Phase => CD * (2 ^ 8 * (A y.1 * W y.2)))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod (Pos) (Pos)]
    have := hprod.const_mul (CD * 2 ^ 8)
    simpa [mul_assoc] using this
  refine hM_int.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · have hfmeas : Measurable (fun y : Phase => f t y) := h.measurable_of_mem ht
    have hKmeas : Measurable (fun y : Phase => ‖rieszKernel 2 (x - position y)‖) :=
      ((pr_rieszKernel_measurable 2).comp
        (measurable_const.sub (continuous_fst : Continuous fun y : Phase => position y).measurable)).norm
    exact (hfmeas.norm.mul hKmeas).aestronglyMeasurable
  · have hdec := hCD t ht y
    have hjb := pr_jb_pow_bound y
    have hK0n : 0 ≤ ‖rieszKernel 2 (x - position y)‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : ‖f t y‖ ≤ CD * (2 ^ 8 * (W y.1 * W y.2)) := by
      calc ‖f t y‖ ≤ CD * japaneseBracket y ^ (-(8 : ℝ)) := hdec
        _ ≤ CD * (2 ^ 8 * (W y.1 * W y.2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hCD0
            simpa [W, position, velocity] using hjb
    calc ‖f t y‖ * ‖rieszKernel 2 (x - position y)‖
        ≤ (CD * (2 ^ 8 * (W y.1 * W y.2))) * ‖rieszKernel 2 (x - position y)‖ :=
          mul_le_mul_of_nonneg_right h1 hK0n
      _ = CD * (2 ^ 8 * (A y.1 * W y.2)) := by
          unfold A position
          ring

/-- Uniform row bound for the transposed pulled-back kernel against the
initial measure `vlasovMeasure f 0`. -/
theorem pl_transposedPulledBackKernel_row_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      (∫ z' : Phase,
        ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖
          ∂(vlasovMeasure f 0)) ≤ C := by
  obtain ⟨CK, hCK0, hCK⟩ := pl_riesz_row_value_bound h
  obtain ⟨Cψ, hCψ0, hCψ⟩ := pl_velocityScore_bounded h
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded h
  refine ⟨Cψ * (CK + CE), mul_nonneg hCψ0 (by linarith), fun t ht z => ?_⟩
  let x0 : Pos := position (Φ t 0 z)
  let F : Phase → ℝ := fun y => ‖linearisedKernel 2 f t y (Φ t 0 z)‖
  have hF_int : Integrable F (vlasovMeasure f t) :=
    (pl_linearisedKernel_integrable h ht (Φ t 0 z)).norm
  have hF_vol : Integrable (fun y : Phase => f t y • F y) (volume : Measure Phase) :=
    (pl_vlasov_integrable h ht F).mp hF_int
  have hK_int := pl_riesz_row_value_integrable h ht x0
  have hE_vol : Integrable (fun y : Phase => CE * ‖f t y‖) (volume : Measure Phase) :=
    (h.classical.integrable t ht).norm.const_mul CE
  have hM_int : Integrable (fun y : Phase =>
      Cψ * (‖f t y‖ * ‖rieszKernel 2 (x0 - position y)‖ + CE * ‖f t y‖))
      (volume : Measure Phase) :=
    ((hK_int.add hE_vol).const_mul Cψ)
  have hbound : ∀ y : Phase, f t y • F y ≤
      Cψ * (‖f t y‖ * ‖rieszKernel 2 (x0 - position y)‖ + CE * ‖f t y‖) := by
    intro y
    have hfy : 0 ≤ f t y := (h.positive t ht y).le
    have hKeq : ‖rieszKernel 2 (position y - x0)‖ =
        ‖rieszKernel 2 (x0 - position y)‖ := by
      rw [show position y - x0 = -(x0 - position y) by abel, rieszKernel_neg, norm_neg]
    have hforce : ‖linearisedForceKernel 2 f t y (Φ t 0 z)‖ ≤
        ‖rieszKernel 2 (x0 - position y)‖ + CE := by
      unfold linearisedForceKernel
      dsimp [x0]
      calc ‖rieszKernel 2 (position y - position (Φ t 0 z)) -
            rieszField 2 f t (position y)‖
          ≤ ‖rieszKernel 2 (position y - position (Φ t 0 z))‖ +
              ‖rieszField 2 f t (position y)‖ := norm_sub_le _ _
        _ ≤ ‖rieszKernel 2 (x0 - position y)‖ + CE := by
            rw [show position y - position (Φ t 0 z) = -(x0 - position y) by
              dsimp [x0]; abel, rieszKernel_neg, norm_neg]
            gcongr
            exact hCE t ht (position y)
    have hlin : F y ≤ Cψ * (‖rieszKernel 2 (x0 - position y)‖ + CE) := by
      unfold F linearisedKernel
      calc ‖⟪velocityScore f t y, linearisedForceKernel 2 f t y (Φ t 0 z)⟫_ℝ‖
          = |⟪velocityScore f t y, linearisedForceKernel 2 f t y (Φ t 0 z)⟫_ℝ| := rfl
        _ ≤ ‖velocityScore f t y‖ * ‖linearisedForceKernel 2 f t y (Φ t 0 z)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ Cψ * (‖rieszKernel 2 (x0 - position y)‖ + CE) :=
            mul_le_mul (hCψ t ht y) hforce (norm_nonneg _) hCψ0
    rw [smul_eq_mul, Real.norm_of_nonneg hfy] at *
    have hmul : f t y * F y ≤ f t y * (Cψ * (‖rieszKernel 2 (x0 - position y)‖ + CE)) :=
      mul_le_mul_of_nonneg_left hlin hfy
    have hfnorm : ‖f t y‖ = f t y := Real.norm_of_nonneg hfy
    calc f t y * F y
        ≤ f t y * (Cψ * (‖rieszKernel 2 (x0 - position y)‖ + CE)) := hmul
      _ = Cψ * (f t y * ‖rieszKernel 2 (x0 - position y)‖ + CE * f t y) := by
          ring
  have hcomp_eq : (fun z' : Phase =>
      ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖) = F ∘ (Φ t 0) := by
    funext z'
    simp [transposedKernel, pulledBackKernel, F]
  have emb := pl_forwardCharacteristic_measurableEmbedding hframe ht
  have hchange : (∫ z' : Phase,
      ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖ ∂(vlasovMeasure f 0)) =
      ∫ y : Phase, F y ∂(vlasovMeasure f t) := by
    rw [hcomp_eq]
    exact (hframe.pushes_measure t ht).integral_comp emb F
  rw [hchange]
  have hmass : (∫ y : Phase, ‖f t y‖ ∂(volume : Measure Phase)) = 1 := by
    have hnorm : (fun y : Phase => ‖f t y‖) = fun y => f t y := by
      funext y; exact Real.norm_of_nonneg (h.positive t ht y).le
    rw [hnorm]
    exact pathLoss_integral_one_proof h ht
  calc (∫ y : Phase, F y ∂(vlasovMeasure f t))
      = ∫ y : Phase, f t y • F y ∂(volume : Measure Phase) :=
        pl_vlasov_integral h ht F
    _ ≤ ∫ y : Phase, Cψ * (‖f t y‖ * ‖rieszKernel 2 (x0 - position y)‖ +
          CE * ‖f t y‖) ∂(volume : Measure Phase) :=
        integral_mono hF_vol hM_int hbound
    _ = Cψ * ((∫ y : Phase, ‖f t y‖ * ‖rieszKernel 2 (x0 - position y)‖
          ∂(volume : Measure Phase)) + CE * (∫ y : Phase, ‖f t y‖
          ∂(volume : Measure Phase))) := by
        rw [integral_const_mul]
        congr 1
        rw [integral_add hK_int hE_vol]
        congr 1
        rw [integral_const_mul]
    _ ≤ Cψ * (CK + CE) := by
        refine mul_le_mul_of_nonneg_left ?_ hCψ0
        have hmass' : (∫ y : Phase, ‖f t y‖ ∂(volume : Measure Phase)) ≤ 1 := by
          rw [hmass]
        have hsum : (∫ y : Phase, ‖f t y‖ * ‖rieszKernel 2 (x0 - position y)‖
              ∂(volume : Measure Phase)) + CE * (∫ y : Phase, ‖f t y‖
              ∂(volume : Measure Phase)) ≤ CK + CE := by
          have h1 := hCK t ht x0
          have h2 : CE * (∫ y : Phase, ‖f t y‖ ∂(volume : Measure Phase)) ≤ CE := by
            calc CE * (∫ y : Phase, ‖f t y‖ ∂(volume : Measure Phase))
                ≤ CE * 1 := mul_le_mul_of_nonneg_left hmass' hCE0
              _ = CE := mul_one CE
          exact add_le_add h1 h2
        exact hsum


/-- Sup-norm action bound for the transposed pulled-back kernel on bounded
continuous tests.  If `|a| ≤ A` then the integral action is bounded by
`C * A` uniformly in `t` and the outer variable `z`. -/
theorem pl_transposedKernel_action_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      ∀ (a : Phase → ℝ) (A : ℝ), 0 ≤ A → Continuous a →
        (∀ z' : Phase, |a z'| ≤ A) → ∀ z : Phase,
          |∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ t) z z' * a z'
              ∂(vlasovMeasure f 0)| ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := pl_transposedPulledBackKernel_row_bound h hframe
  refine ⟨C, hC0, fun t ht a A hA ha hbound z => ?_⟩
  have hKint : Integrable (fun z' : Phase =>
      transposedKernel (pulledBackKernel 2 f Φ t) z z') (vlasovMeasure f 0) :=
    pl_transposedPulledBackKernel_integrable h hframe ht z
  have hKnorm : Integrable (fun z' : Phase =>
      ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖) (vlasovMeasure f 0) :=
    hKint.norm
  have hmajor : Integrable (fun z' : Phase =>
      A * ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖) (vlasovMeasure f 0) :=
    hKnorm.const_mul A
  have hprod : Integrable (fun z' : Phase =>
      transposedKernel (pulledBackKernel 2 f Φ t) z z' * a z') (vlasovMeasure f 0) := by
    refine hmajor.mono' ?_ (Filter.Eventually.of_forall fun z' => ?_)
    · exact hKint.aestronglyMeasurable.mul ha.measurable.aestronglyMeasurable
    · calc ‖transposedKernel (pulledBackKernel 2 f Φ t) z z' * a z'‖
          = ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖ * |a z'| := by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖ * A :=
              mul_le_mul_of_nonneg_left (hbound z') (norm_nonneg _)
        _ = A * ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖ := mul_comm _ _
  calc |∫ z' : Phase,
        transposedKernel (pulledBackKernel 2 f Φ t) z z' * a z'
          ∂(vlasovMeasure f 0)|
      = ‖∫ z' : Phase,
        transposedKernel (pulledBackKernel 2 f Φ t) z z' * a z'
          ∂(vlasovMeasure f 0)‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ z' : Phase, ‖transposedKernel (pulledBackKernel 2 f Φ t) z z' * a z'‖
          ∂(vlasovMeasure f 0) := norm_integral_le_integral_norm _
    _ ≤ ∫ z' : Phase, A * ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖
          ∂(vlasovMeasure f 0) := by
        refine integral_mono hprod.norm hmajor ?_
        intro z'
        calc ‖transposedKernel (pulledBackKernel 2 f Φ t) z z' * a z'‖
            = ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖ * |a z'| := by
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖ * A :=
                mul_le_mul_of_nonneg_left (hbound z') (norm_nonneg _)
          _ = A * ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖ := mul_comm _ _
    _ = A * (∫ z' : Phase,
          ‖transposedKernel (pulledBackKernel 2 f Φ t) z z'‖ ∂(vlasovMeasure f 0)) := by
        rw [integral_const_mul]
    _ ≤ A * C := mul_le_mul_of_nonneg_left (hC t ht z) hA
    _ = C * A := mul_comm _ _


/-- Specialisation of `pl_transposedKernel_action_bound` to a
`C_b^1`-bounded test `IsCbOneBound a A` (in particular `0 ≤ A` and
`|a| ≤ A`). -/
theorem pl_transposedKernel_action_bound_cbOne {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      ∀ (a : Phase → ℝ) (A : ℝ), IsCbOneBound a A → ∀ z : Phase,
        |∫ z' : Phase,
          transposedKernel (pulledBackKernel 2 f Φ t) z z' * a z'
            ∂(vlasovMeasure f 0)| ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := pl_transposedKernel_action_bound h hframe
  refine ⟨C, hC0, fun t ht a A hA z => ?_⟩
  refine hC t ht a A hA.1 hA.2.1.continuous (fun z' => ?_) z
  have hb := hA.2.2 z'
  have hnn : 0 ≤ ‖fderiv ℝ a z'‖ := norm_nonneg _
  linarith [abs_nonneg (a z')]

end RieszChaos.ProofsB
