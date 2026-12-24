module

public import RieszChaos.ProofsB.FlatExistence

/-!
# Weighted Schur bounds for the near (singular) remainder on a flat profile
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.FlatM4

namespace RieszChaos.FlatM4

/-- Decay-weighted tail bound for the regularised kernel difference. -/
lemma flat_diffKernel_jb_bound {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ x : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1) -
          regularisedKernel α χ R (x - w.1)‖ *
        ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ∂(volume : Measure Phase) ≤
        ENNReal.ofReal C * pr_tailN α R := by
  have hAint : Integrable (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  set IA : ℝ := ∫ y : Pos, (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))
  have hIA0 : 0 ≤ IA := integral_nonneg fun y => by positivity
  refine ⟨IA, hIA0, fun R hR x => ?_⟩
  let G : Phase → ENNReal := fun w =>
    Set.indicator (Metric.closedBall (0 : Pos) (2 * R))
      (fun h : Pos => ENNReal.ofReal ‖rieszKernel α h‖) (x - w.1)
  have hGmeas : Measurable G := by
    have hbase : Measurable (fun h : Pos => ENNReal.ofReal ‖rieszKernel α h‖) :=
      ENNReal.measurable_ofReal.comp (pr_rieszKernel_measurable α).norm
    have hm : MeasurableSet (Metric.closedBall (0 : Pos) (2 * R)) :=
      Metric.isClosed_closedBall.measurableSet
    have hind : Measurable (Set.indicator (Metric.closedBall (0 : Pos) (2 * R))
        (fun h : Pos => ENNReal.ofReal ‖rieszKernel α h‖)) := hbase.indicator hm
    exact hind.comp (measurable_const.sub measurable_fst)
  have hproddecay : ∀ w : Phase,
      ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ≤
        ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ))) *
          ENNReal.ofReal ((1 + ‖w.2‖ ^ 2) ^ (-(2 : ℝ))) := by
    intro w
    rcases w with ⟨y, v⟩
    have hle := one_add_phaseNormSq_rpow_neg_four_le y v
    have hnn0 : 0 ≤ 1 + phaseNormSq ((y, v) : Phase) := by
      linarith [phaseNormSq_nonneg ((y, v) : Phase)]
    have hjb : japaneseBracket ((y, v) : Phase) ^ (-(8 : ℝ)) =
        (1 + phaseNormSq ((y, v) : Phase)) ^ (-(4 : ℝ)) := by
      unfold japaneseBracket
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn0]
      congr 1
      norm_num
    have hnn1 : 0 ≤ (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [hjb, ← ENNReal.ofReal_mul hnn1]
    exact ENNReal.ofReal_le_ofReal hle
  have hmono : ∀ w : Phase,
      ENNReal.ofReal ‖rieszKernel α (x - w.1) -
          regularisedKernel α χ R (x - w.1)‖ *
        ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ≤
      G w * ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ))) *
        ENNReal.ofReal ((1 + ‖w.2‖ ^ 2) ^ (-(2 : ℝ))) := by
    intro w
    have h1 : ENNReal.ofReal ‖rieszKernel α (x - w.1) -
        regularisedKernel α χ R (x - w.1)‖ ≤ G w :=
      pr_diff_enn_le hχ hR (x - w.1)
    calc ENNReal.ofReal ‖rieszKernel α (x - w.1) -
          regularisedKernel α χ R (x - w.1)‖ *
        ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))
        ≤ G w * (ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ))) *
            ENNReal.ofReal ((1 + ‖w.2‖ ^ 2) ^ (-(2 : ℝ)))) :=
          mul_le_mul h1 (hproddecay w) bot_le bot_le
      _ = _ := by ring
  have hAy : ∀ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ≤ 1 := by
    intro y
    have hbase : 1 ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    have hle := Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num : (-(2 : ℝ)) ≤ 0)
    rw [show (1 : ENNReal) = ENNReal.ofReal 1 by rw [ENNReal.ofReal_one]]
    exact ENNReal.ofReal_le_ofReal hle
  have hmeasA : Measurable (fun y : Pos => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))) := by
    have hcont : Continuous (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun y => Or.inl (by
          change (1 : ℝ) + ‖y‖ ^ 2 ≠ 0
          have h2 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
          nlinarith))
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hmeasG : Measurable (fun w : Phase => G w *
      ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ)))) :=
    hGmeas.mul (hmeasA.comp measurable_fst)
  have hmeasA2 : Measurable (fun w : Phase => ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ)))) :=
    hmeasA.comp measurable_fst
  have hmeasB2 : Measurable (fun w : Phase => ENNReal.ofReal ((1 + ‖w.2‖ ^ 2) ^ (-(2 : ℝ)))) :=
    hmeasA.comp measurable_snd
  calc ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1) -
        regularisedKernel α χ R (x - w.1)‖ *
        ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ∂(volume : Measure Phase)
      ≤ ∫⁻ w : Phase, (G w * ENNReal.ofReal ((1 + ‖w.1‖ ^ 2) ^ (-(2 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖w.2‖ ^ 2) ^ (-(2 : ℝ))) ∂(volume : Measure Phase) :=
        lintegral_mono hmono
    _ = (∫⁻ y : Pos, G (y, (0 : Pos)) *
          ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ∂(volume : Measure Pos)) *
        ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)))
          ∂(volume : Measure Pos) := by
        rw [Measure.volume_eq_prod]
        simpa only [mul_assoc] using
          lintegral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
            (f := fun y : Pos => G (y, 0) *
              ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))))
            (g := fun v : Pos => ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ))))
            (by
              have hm : Measurable (fun y : Pos => G (y, (0 : Pos))) :=
                hGmeas.comp (measurable_id.prodMk measurable_const)
              exact (hm.mul hmeasA).aemeasurable)
            hmeasA.aemeasurable
    _ ≤ pr_tailN α R * ENNReal.ofReal IA := by
        have hfirst : ∫⁻ y : Pos, G (y, (0 : Pos)) *
            ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ∂(volume : Measure Pos) ≤
            pr_tailN α R := by
          have hpt : ∀ y : Pos, G (y, (0 : Pos)) *
              ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ))) ≤ G (y, (0 : Pos)) := by
            intro y
            calc G (y, (0 : Pos)) * ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(2 : ℝ)))
                ≤ G (y, (0 : Pos)) * 1 := mul_le_mul_of_nonneg_left (hAy y) bot_le
              _ = G (y, (0 : Pos)) := mul_one _
          refine (lintegral_mono hpt).trans_eq ?_
          have hGeq : (fun y : Pos => G (y, (0 : Pos))) =
              fun y : Pos => Set.indicator (Metric.closedBall (0 : Pos) (2 * R))
                (fun h : Pos => ENNReal.ofReal ‖rieszKernel α h‖) (x - y) := by
            funext y
            simp [G]
          rw [hGeq, lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
            (fun h : Pos => Set.indicator (Metric.closedBall (0 : Pos) (2 * R))
              (fun h : Pos => ENNReal.ofReal ‖rieszKernel α h‖) h) x]
          unfold pr_tailN
          rw [lintegral_indicator (Metric.isClosed_closedBall.measurableSet)]
        have hsecond : ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)))
            ∂(volume : Measure Pos) = ENNReal.ofReal IA :=
          (ofReal_integral_eq_lintegral_ofReal hAint
            (Filter.Eventually.of_forall fun y => by positivity)).symm
        rw [hsecond]
        exact mul_le_mul_of_nonneg_right hfirst bot_le
    _ = ENNReal.ofReal IA * pr_tailN α R := by rw [mul_comm]

/-- Half-power decay `f_t^{1/2} ≤ √C₀ ⟨z⟩^{-8}`. -/
lemma flat_value_half_decay {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      (f t w) ^ (1 / 2 : ℝ) ≤ C * japaneseBracket w ^ (-(8 : ℝ)) := by
  obtain ⟨C0, hC0, hdecay⟩ := flat_decay16 h
  refine ⟨Real.sqrt C0, Real.sqrt_nonneg _, fun t ht w => ?_⟩
  have hnn := h.nonnegative t ht w
  have hb := hdecay t ht w
  have hnorm : ‖f t w‖ = f t w := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hnorm] at hb
  have hpos : 0 < japaneseBracket w := by
    unfold japaneseBracket
    exact Real.sqrt_pos.mpr (by linarith [phaseNormSq_nonneg w])
  calc (f t w) ^ (1 / 2 : ℝ)
      ≤ (C0 * japaneseBracket w ^ (-(16 : ℝ))) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hnn hb (by norm_num)
    _ = Real.sqrt C0 * (japaneseBracket w ^ (-(16 : ℝ))) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow hC0 (Real.rpow_nonneg hpos.le _),
          show C0 ^ (1 / 2 : ℝ) = Real.sqrt C0 by rw [Real.sqrt_eq_rpow]]
    _ = Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ)) := by
        congr 1
        rw [← Real.rpow_mul hpos.le]
        congr 1
        norm_num

/-- Row bound for the near kernel against `flatWeight_t dμ_t`. -/
lemma flat_near_row_kernel_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1) -
          regularisedKernel α χ R (x - w.1)‖ *
        ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤
        ENNReal.ofReal C * pr_tailN α R := by
  obtain ⟨Cdk, hCdk0, hCdkb⟩ := flat_diffKernel_jb_bound hα hχ
  obtain ⟨C0, hC0, hdecay⟩ := flat_decay16 h
  obtain ⟨M, hM1, hM⟩ := flat_value_le_bound h
  have hM0 : 0 ≤ M := by linarith
  have hM14 : 0 ≤ M ^ (1 / 4 : ℝ) := Real.rpow_nonneg hM0 _
  have hsqrt : 0 ≤ Real.sqrt C0 := Real.sqrt_nonneg _
  refine ⟨M ^ (1 / 4 : ℝ) * Real.sqrt C0 * Cdk,
    mul_nonneg (mul_nonneg hM14 hsqrt) hCdk0, fun R hR t ht x => ?_⟩
  let G : Phase → ENNReal := fun w => ENNReal.ofReal ‖rieszKernel α (x - w.1) -
      regularisedKernel α χ R (x - w.1)‖
  have hGmeas : Measurable G := by
    have hcont : Continuous (fun h : Pos => regularisedKernel α χ R h) :=
      pr_regKernel_continuous hα hχ hR
    have h1 : Measurable (fun w : Phase => rieszKernel α (x - w.1)) :=
      (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
    have h2 : Measurable (fun w : Phase => regularisedKernel α χ R (x - w.1)) :=
      hcont.measurable.comp (measurable_const.sub measurable_fst)
    exact ENNReal.measurable_ofReal.comp (h1.sub h2).norm
  have hconv : ∫⁻ w : Phase, G w * ENNReal.ofReal (flatWeight f t w)
      ∂(vlasovMeasure f t) =
      ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
        (G w * ENNReal.ofReal (flatWeight f t w)) ∂(volume : Measure Phase) := by
    unfold vlasovMeasure
    have hmeas : Measurable (fun w : Phase => G w * ENNReal.ofReal (flatWeight f t w)) :=
      hGmeas.mul (ENNReal.measurable_ofReal.comp
        (flatWeight_measurable t (h.schwartz.contDiff t ht).continuous))
    exact lintegral_withDensity_eq_lintegral_mul _ (flat_density_measurable h ht) hmeas
  rw [hconv]
  have hhalf := flat_value_half_decay h
  obtain ⟨Cdec, hCdec0, hCdecb⟩ := hhalf
  -- we use the sharper constant `√C0` from this same argument
  have hhalfB : ∀ w : Phase, (f t w) ^ (1 / 2 : ℝ) ≤
      Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ)) := by
    intro w
    have hnn := h.nonnegative t ht w
    have hb := hdecay t ht w
    have hnorm : ‖f t w‖ = f t w := by rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm] at hb
    have hpos : 0 < japaneseBracket w := by
      unfold japaneseBracket
      exact Real.sqrt_pos.mpr (by linarith [phaseNormSq_nonneg w])
    calc (f t w) ^ (1 / 2 : ℝ)
        ≤ (C0 * japaneseBracket w ^ (-(16 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hnn hb (by norm_num)
      _ = Real.sqrt C0 * (japaneseBracket w ^ (-(16 : ℝ))) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow hC0 (Real.rpow_nonneg hpos.le _),
            show C0 ^ (1 / 2 : ℝ) = Real.sqrt C0 by rw [Real.sqrt_eq_rpow]]
      _ = Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ)) := by
          congr 1
          rw [← Real.rpow_mul hpos.le]
          congr 1
          norm_num
  have hpoint : ∀ w : Phase, ENNReal.ofReal (f t w) *
      (G w * ENNReal.ofReal (flatWeight f t w)) ≤
      ENNReal.ofReal (M ^ (1 / 4 : ℝ) * Real.sqrt C0) *
        (G w * ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))) := by
    intro w
    have hnn := h.nonnegative t ht w
    have hfrac : (f t w) ^ (3 / 4 : ℝ) ≤
        M ^ (1 / 4 : ℝ) * Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ)) := by
      by_cases hz : f t w = 0
      · rw [hz, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
        have hposw : 0 < japaneseBracket w := by
          unfold japaneseBracket
          exact Real.sqrt_pos.mpr (by linarith [phaseNormSq_nonneg w])
        exact mul_nonneg (mul_nonneg hM14 hsqrt) (Real.rpow_nonneg hposw.le _)
      · have hpos : 0 < f t w := lt_of_le_of_ne hnn (Ne.symm hz)
        have h1 : (f t w) ^ (3 / 4 : ℝ) ≤ M ^ (1 / 4 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := by
          calc (f t w) ^ (3 / 4 : ℝ)
              = (f t w) ^ (1 / 2 : ℝ) * (f t w) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_add hpos]; congr 1; norm_num
            _ ≤ (f t w) ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hnn (hM t ht w) (by norm_num)) (Real.rpow_nonneg hnn _)
            _ = M ^ (1 / 4 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := by ring
        calc (f t w) ^ (3 / 4 : ℝ)
            ≤ M ^ (1 / 4 : ℝ) * (f t w) ^ (1 / 2 : ℝ) := h1
          _ ≤ M ^ (1 / 4 : ℝ) * (Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ))) :=
              mul_le_mul_of_nonneg_left (hhalfB w) hM14
          _ = M ^ (1 / 4 : ℝ) * Real.sqrt C0 * japaneseBracket w ^ (-(8 : ℝ)) := by ring
    calc ENNReal.ofReal (f t w) * (G w * ENNReal.ofReal (flatWeight f t w))
        = G w * ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by
          have h1 : ENNReal.ofReal (f t w) * ENNReal.ofReal (flatWeight f t w) =
              ENNReal.ofReal ((f t w) ^ (3 / 4 : ℝ)) := by
            rw [← ENNReal.ofReal_mul hnn, mul_comm (f t w) (flatWeight f t w),
              flatWeight_mul (f := f) (t := t) w hnn]
          rw [← mul_assoc, mul_comm (ENNReal.ofReal (f t w)), mul_assoc, h1]
      _ ≤ G w * ENNReal.ofReal (M ^ (1 / 4 : ℝ) * Real.sqrt C0 *
            japaneseBracket w ^ (-(8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hfrac) bot_le
      _ = ENNReal.ofReal (M ^ (1 / 4 : ℝ) * Real.sqrt C0) *
            (G w * ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hM14 hsqrt)]
          ring
  calc ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
        (G w * ENNReal.ofReal (flatWeight f t w)) ∂(volume : Measure Phase)
      ≤ ∫⁻ w : Phase, ENNReal.ofReal (M ^ (1 / 4 : ℝ) * Real.sqrt C0) *
          (G w * ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))))
          ∂(volume : Measure Phase) := lintegral_mono hpoint
    _ = ENNReal.ofReal (M ^ (1 / 4 : ℝ) * Real.sqrt C0) *
          ∫⁻ w : Phase, G w * ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))
            ∂(volume : Measure Phase) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (M ^ (1 / 4 : ℝ) * Real.sqrt C0) *
          (ENNReal.ofReal Cdk * pr_tailN α R) := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        simpa [G] using hCdkb R hR x
    _ = ENNReal.ofReal (M ^ (1 / 4 : ℝ) * Real.sqrt C0 * Cdk) * pr_tailN α R := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hM14 hsqrt)]

/-- Column bound for the near kernel against `f_t^{1/2} dz`. -/
lemma flat_near_col_kernel_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (w.1 - x) -
          regularisedKernel α χ R (w.1 - x)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase) ≤
        ENNReal.ofReal C * pr_tailN α R := by
  obtain ⟨Cdk, hCdk0, hCdkb⟩ := flat_diffKernel_jb_bound hα hχ
  obtain ⟨Cdec, hCdec0, hCdecb⟩ := flat_value_half_decay h
  refine ⟨Cdec * Cdk, mul_nonneg hCdec0 hCdk0, fun R hR t ht x => ?_⟩
  have hsym : ∀ w : Phase, ‖rieszKernel α (w.1 - x) -
      regularisedKernel α χ R (w.1 - x)‖ =
      ‖rieszKernel α (x - w.1) - regularisedKernel α χ R (x - w.1)‖ := by
    intro w
    have hneg : w.1 - x = -(x - w.1) := by abel
    have hRodd : regularisedKernel α χ R (-(x - w.1)) =
        -regularisedKernel α χ R (x - w.1) := by
      rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos hR]
      rw [norm_neg, rieszKernel_neg α (x - w.1), smul_neg]
    rw [hneg, rieszKernel_neg α (x - w.1), hRodd]
    have hsub : -rieszKernel α (x - w.1) - -regularisedKernel α χ R (x - w.1) =
        -(rieszKernel α (x - w.1) - regularisedKernel α χ R (x - w.1)) := by abel
    rw [hsub, norm_neg]
  have hpoint : ∀ w : Phase, ENNReal.ofReal ‖rieszKernel α (w.1 - x) -
      regularisedKernel α χ R (w.1 - x)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal Cdec * (ENNReal.ofReal ‖rieszKernel α (x - w.1) -
          regularisedKernel α χ R (x - w.1)‖ *
        ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))) := by
    intro w
    have h1 : ENNReal.ofReal ‖rieszKernel α (w.1 - x) -
        regularisedKernel α χ R (w.1 - x)‖ =
        ENNReal.ofReal ‖rieszKernel α (x - w.1) -
          regularisedKernel α χ R (x - w.1)‖ := by rw [hsym w]
    rw [h1]
    calc ENNReal.ofReal ‖rieszKernel α (x - w.1) -
          regularisedKernel α χ R (x - w.1)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ))
        ≤ ENNReal.ofReal ‖rieszKernel α (x - w.1) -
            regularisedKernel α χ R (x - w.1)‖ *
          ENNReal.ofReal (Cdec * japaneseBracket w ^ (-(8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hCdecb t ht w)) bot_le
      _ = ENNReal.ofReal Cdec * (ENNReal.ofReal ‖rieszKernel α (x - w.1) -
            regularisedKernel α χ R (x - w.1)‖ *
          ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))) := by
          rw [ENNReal.ofReal_mul hCdec0]
          ring
  calc ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (w.1 - x) -
        regularisedKernel α χ R (w.1 - x)‖ *
        ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) ∂(volume : Measure Phase)
      ≤ ∫⁻ w : Phase, ENNReal.ofReal Cdec *
          (ENNReal.ofReal ‖rieszKernel α (x - w.1) -
            regularisedKernel α χ R (x - w.1)‖ *
            ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ)))) ∂(volume : Measure Phase) :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal Cdec * ∫⁻ w : Phase,
          ENNReal.ofReal ‖rieszKernel α (x - w.1) -
            regularisedKernel α χ R (x - w.1)‖ *
            ENNReal.ofReal (japaneseBracket w ^ (-(8 : ℝ))) ∂(volume : Measure Phase) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal Cdec * (ENNReal.ofReal Cdk * pr_tailN α R) :=
        mul_le_mul_of_nonneg_left (hCdkb R hR x) bot_le
    _ = ENNReal.ofReal (Cdec * Cdk) * pr_tailN α R := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hCdec0]

/-- Row weighted Schur bound for the near kernel. -/
lemma flat_near_weighted_row_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ∫⁻ z' : Phase,
        ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal C * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z) := by
  obtain ⟨CR, hCR0, hCRb⟩ := flat_near_row_kernel_bound h hα hχ
  obtain ⟨Cψ, hCψ0, hCψb⟩ := flat_score_bound h hα D
  let Crow : ℝ := Cψ * CR
  have hCrow0 : 0 ≤ Crow := mul_nonneg hCψ0 hCR0
  refine ⟨Crow, hCrow0, fun R hR t ht z => ?_⟩
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hwt : ∀ w : Phase, flatWeight f 0 (D.Φ 0 t w) = flatWeight f t w := by
    intro w
    unfold flatWeight
    rw [D.density_backward t ht w]
  have hcomp : ∀ w : Phase, D.Φ t 0 (D.Φ 0 t w) = w := fun w => by
    rw [D.frame.characteristics.composition t ht 0 hh t ht w,
      D.frame.characteristics.identity t ht w]
  let y : Phase := D.Φ t 0 z
  have hL := flat_linearisedKernel_measurable h hα ht
  have hF := flat_pr_farK_measurable h hα D hχ hR ht
  have hΦ : Measurable (D.Φ t 0) := (D.frame.pushes_measure t ht).measurable
  have hmap : Measurable (fun z' : Phase => (D.Φ t 0 z, D.Φ t 0 z')) :=
    measurable_const.prodMk (hΦ.comp measurable_id)
  have hpull_meas : Measurable (fun z' : Phase => pulledBackKernel α f D.Φ t z z') := by
    have hEq : (fun z' : Phase => pulledBackKernel α f D.Φ t z z') =
        Function.uncurry (linearisedKernel α f t) ∘
          (fun z' : Phase => (D.Φ t 0 z, D.Φ t 0 z')) := by
      funext z'; rfl
    rw [hEq]
    exact hL.comp hmap
  have hfar_meas : Measurable (fun z' : Phase => pr_farK α f D.Φ χ R t z z') := by
    have hposmeas : Measurable (fun z' : Phase => (D.Φ t 0 z').1) :=
      measurable_fst.comp hΦ
    have hRKmeas : Measurable (fun z' : Phase =>
        regularisedKernel α χ R (y.1 - (D.Φ t 0 z').1)) :=
      (pr_regKernel_continuous hα hχ hR).measurable.comp
        (measurable_const.sub hposmeas)
    have hforce_meas : Measurable (fun z' : Phase =>
        regularisedKernel α χ R (y.1 - (D.Φ t 0 z').1) -
          rieszField α f t y.1) :=
      hRKmeas.sub measurable_const
    have hEq : (fun z' : Phase => pr_farK α f D.Φ χ R t z z') =
        fun z' : Phase => ⟪velocityScore f t y,
          regularisedKernel α χ R (y.1 - (D.Φ t 0 z').1) -
            rieszField α f t y.1⟫_ℝ := by
      funext z'
      rfl
    rw [hEq]
    exact Measurable.inner measurable_const hforce_meas
  have hwmeas : Measurable (fun z' : Phase => flatWeight f 0 z') :=
    flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
  have hmeas_g : Measurable (fun z' : Phase =>
      ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
        ENNReal.ofReal (flatWeight f 0 z')) :=
    (hpull_meas.sub hfar_meas).eNorm.mul (ENNReal.measurable_ofReal.comp hwmeas)
  have hrew : ∫⁻ z' : Phase,
      ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
        ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) =
      ∫⁻ w : Phase,
        ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w) -
          pr_farK α f D.Φ χ R t z (D.Φ 0 t w)‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) := by
    have hmpb := D.frame.pushes_measure_backward t ht
    rw [← hmpb.lintegral_comp hmeas_g]
    refine lintegral_congr fun w => ?_
    rw [hwt w]
  rw [hrew]
  have hstep : ∀ w : Phase,
      ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w) -
          pr_farK α f D.Φ χ R t z (D.Φ 0 t w)‖ₑ *
        ENNReal.ofReal (flatWeight f t w) ≤
      ENNReal.ofReal ‖velocityScore f t y‖ *
        (ENNReal.ofReal ‖rieszKernel α (y.1 - w.1) -
            regularisedKernel α χ R (y.1 - w.1)‖ *
          ENNReal.ofReal (flatWeight f t w)) := by
    intro w
    have heq : pulledBackKernel α f D.Φ t z (D.Φ 0 t w) -
        pr_farK α f D.Φ χ R t z (D.Φ 0 t w) =
        ⟪velocityScore f t y, rieszKernel α (y.1 - w.1) -
          regularisedKernel α χ R (y.1 - w.1)⟫_ℝ := by
      have := pr_pulled_sub_far (α := α) f D.Φ χ R t z (D.Φ 0 t w)
      simpa [y, hcomp w] using this
    have hnorm : ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w) -
        pr_farK α f D.Φ χ R t z (D.Φ 0 t w)‖ ≤
        ‖velocityScore f t y‖ * ‖rieszKernel α (y.1 - w.1) -
          regularisedKernel α χ R (y.1 - w.1)‖ := by
      rw [heq]
      exact abs_real_inner_le_norm _ _
    have h1 : ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w) -
        pr_farK α f D.Φ χ R t z (D.Φ 0 t w)‖ₑ ≤
        ENNReal.ofReal (‖velocityScore f t y‖ * ‖rieszKernel α (y.1 - w.1) -
          regularisedKernel α χ R (y.1 - w.1)‖) := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hnorm)
    calc ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w) -
          pr_farK α f D.Φ χ R t z (D.Φ 0 t w)‖ₑ *
        ENNReal.ofReal (flatWeight f t w)
        ≤ ENNReal.ofReal (‖velocityScore f t y‖ * ‖rieszKernel α (y.1 - w.1) -
            regularisedKernel α χ R (y.1 - w.1)‖) *
          ENNReal.ofReal (flatWeight f t w) :=
          mul_le_mul_of_nonneg_right h1 bot_le
      _ = ENNReal.ofReal ‖velocityScore f t y‖ *
          (ENNReal.ofReal ‖rieszKernel α (y.1 - w.1) -
            regularisedKernel α χ R (y.1 - w.1)‖ *
            ENNReal.ofReal (flatWeight f t w)) := by
          rw [ENNReal.ofReal_mul (norm_nonneg _)]
          ring
  have hscoreW : ‖velocityScore f t y‖ ≤ Cψ * flatWeight f 0 z := by
    have hb := hCψb t ht y
    have hdens : f t y = f 0 z := D.density_forward t ht z
    rw [hdens] at hb
    by_cases hz : f 0 z = 0
    · have h0 : ‖velocityScore f t y‖ = 0 := by
        apply le_antisymm _ (norm_nonneg _)
        have hb0 : ‖velocityScore f t y‖ ≤ Cψ * (0 : ℝ) ^ (-(1 / 4 : ℝ)) := by
          simpa [hz] using hb
        simpa [Real.zero_rpow (by norm_num : (-(1 / 4 : ℝ)) ≠ 0)] using hb0
      rw [h0]
      exact mul_nonneg hCψ0 (le_of_lt (flatWeight_pos f 0 z (h.nonnegative 0 hh z)))
    · have hw : flatWeight f 0 z = (f 0 z) ^ (-(1 / 4 : ℝ)) := by
        simp [flatWeight, hz]
      rw [hw]
      exact hb
  have hmain : ∫⁻ w : Phase,
      ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w) -
        pr_farK α f D.Φ χ R t z (D.Φ 0 t w)‖ₑ *
        ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤
      ENNReal.ofReal ‖velocityScore f t y‖ * (ENNReal.ofReal CR * pr_tailN α R) := by
    calc ∫⁻ w : Phase, ‖pulledBackKernel α f D.Φ t z (D.Φ 0 t w) -
            pr_farK α f D.Φ χ R t z (D.Φ 0 t w)‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t)
        ≤ ∫⁻ w : Phase, ENNReal.ofReal ‖velocityScore f t y‖ *
            (ENNReal.ofReal ‖rieszKernel α (y.1 - w.1) -
                regularisedKernel α χ R (y.1 - w.1)‖ *
              ENNReal.ofReal (flatWeight f t w)) ∂(vlasovMeasure f t) :=
          lintegral_mono hstep
      _ = ENNReal.ofReal ‖velocityScore f t y‖ *
            ∫⁻ w : Phase, ENNReal.ofReal ‖rieszKernel α (y.1 - w.1) -
                regularisedKernel α χ R (y.1 - w.1)‖ *
              ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal ‖velocityScore f t y‖ * (ENNReal.ofReal CR * pr_tailN α R) :=
          mul_le_mul_of_nonneg_left (hCRb R hR t ht y.1) bot_le
  have hfin : ENNReal.ofReal ‖velocityScore f t y‖ * (ENNReal.ofReal CR * pr_tailN α R) ≤
      ENNReal.ofReal Crow * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z) := by
    have h1 : ENNReal.ofReal ‖velocityScore f t y‖ ≤
        ENNReal.ofReal Cψ * ENNReal.ofReal (flatWeight f 0 z) := by
      rw [← ENNReal.ofReal_mul hCψ0]
      exact ENNReal.ofReal_le_ofReal hscoreW
    calc ENNReal.ofReal ‖velocityScore f t y‖ * (ENNReal.ofReal CR * pr_tailN α R)
        ≤ (ENNReal.ofReal Cψ * ENNReal.ofReal (flatWeight f 0 z)) *
            (ENNReal.ofReal CR * pr_tailN α R) :=
          mul_le_mul_of_nonneg_right h1 bot_le
      _ = (ENNReal.ofReal Cψ * ENNReal.ofReal CR) * pr_tailN α R *
            ENNReal.ofReal (flatWeight f 0 z) := by ring
      _ = ENNReal.ofReal Crow * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z) := by
          dsimp [Crow]
          rw [← ENNReal.ofReal_mul hCψ0]
  exact hmain.trans hfin

/-- Column weighted Schur bound for the near kernel. -/
lemma flat_near_weighted_col_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ t ∈ profileTimeInterval T, ∀ z' : Phase,
      ∫⁻ z : Phase,
        ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
          ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal C * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z') := by
  obtain ⟨CC, hCC0, hCCb⟩ := flat_near_col_kernel_bound h hα hχ
  obtain ⟨Cder, hCder0, hCderb⟩ := flat_fderiv_time_bound h hα D
    (ell := 1 / 4) (by constructor <;> norm_num)
  have hCderb' : ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      ‖fderiv ℝ (f t) w‖ ≤ Cder * (f t w) ^ (3 / 4 : ℝ) := by
    intro t ht w
    have h1 := hCderb t ht w
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h1
    exact h1
  obtain ⟨c0, hc0pos, hc0b⟩ := flatWeight_lower_bound h
  let Ccol : ℝ := (Cder * CC) / c0
  have hCcol0 : 0 ≤ Ccol := div_nonneg (mul_nonneg hCder0 hCC0) (le_of_lt hc0pos)
  refine ⟨Ccol, hCcol0, fun R hR t ht z' => ?_⟩
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hwt : ∀ w : Phase, flatWeight f 0 (D.Φ 0 t w) = flatWeight f t w := by
    intro w
    unfold flatWeight
    rw [D.density_backward t ht w]
  have hcomp : ∀ w : Phase, D.Φ t 0 (D.Φ 0 t w) = w := fun w => by
    rw [D.frame.characteristics.composition t ht 0 hh t ht w,
      D.frame.characteristics.identity t ht w]
  let y' : Phase := D.Φ t 0 z'
  have hL := flat_linearisedKernel_measurable h hα ht
  have hF := flat_pr_farK_measurable h hα D hχ hR ht
  have hΦ : Measurable (D.Φ t 0) := (D.frame.pushes_measure t ht).measurable
  have hmapΦ : Measurable (fun z : Phase => (D.Φ t 0 z, D.Φ t 0 z')) :=
    (hΦ.comp measurable_id).prodMk measurable_const
  have hpull_meas : Measurable (fun z : Phase => pulledBackKernel α f D.Φ t z z') := by
    have hEq : (fun z : Phase => pulledBackKernel α f D.Φ t z z') =
        Function.uncurry (linearisedKernel α f t) ∘
          (fun z : Phase => (D.Φ t 0 z, D.Φ t 0 z')) := by
      funext z; rfl
    rw [hEq]
    exact hL.comp hmapΦ
  have hfar_meas : Measurable (fun z : Phase => pr_farK α f D.Φ χ R t z z') := by
    have hmap : Measurable (fun z : Phase => (z, z')) :=
      measurable_id.prodMk measurable_const
    have hEq : (fun z : Phase => pr_farK α f D.Φ χ R t z z') =
        Function.uncurry (pr_farK α f D.Φ χ R t) ∘
          (fun z : Phase => (z, z')) := by
      funext z; rfl
    rw [hEq]
    exact hF.comp hmap
  have hwmeas : Measurable (fun z : Phase => flatWeight f 0 z) :=
    flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
  have hmeas_g : Measurable (fun z : Phase =>
      ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
        ENNReal.ofReal (flatWeight f 0 z)) :=
    (hpull_meas.sub hfar_meas).eNorm.mul (ENNReal.measurable_ofReal.comp hwmeas)
  have hrew : ∫⁻ z : Phase,
      ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
        ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) =
      ∫⁻ w : Phase,
        ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
          pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) := by
    have hmpb := D.frame.pushes_measure_backward t ht
    rw [← hmpb.lintegral_comp hmeas_g]
    refine lintegral_congr fun w => ?_
    rw [hwt w]
  rw [hrew]
  have hstep : ∀ w : Phase,
      ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
          pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
        ENNReal.ofReal (flatWeight f t w) ≤
      ENNReal.ofReal ‖velocityScore f t w‖ *
        (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
            regularisedKernel α χ R (w.1 - y'.1)‖ *
          ENNReal.ofReal (flatWeight f t w)) := by
    intro w
    have heq : pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
        pr_farK α f D.Φ χ R t (D.Φ 0 t w) z' =
        ⟪velocityScore f t w, rieszKernel α (w.1 - y'.1) -
          regularisedKernel α χ R (w.1 - y'.1)⟫_ℝ := by
      have := pr_pulled_sub_far (α := α) f D.Φ χ R t (D.Φ 0 t w) z'
      simpa [y', hcomp w] using this
    have hnorm : ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
        pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ ≤
        ‖velocityScore f t w‖ * ‖rieszKernel α (w.1 - y'.1) -
          regularisedKernel α χ R (w.1 - y'.1)‖ := by
      rw [heq]
      exact abs_real_inner_le_norm _ _
    have h1 : ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
        pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ ≤
        ENNReal.ofReal (‖velocityScore f t w‖ * ‖rieszKernel α (w.1 - y'.1) -
          regularisedKernel α χ R (w.1 - y'.1)‖) := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hnorm)
    calc ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
          pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
        ENNReal.ofReal (flatWeight f t w)
        ≤ ENNReal.ofReal (‖velocityScore f t w‖ * ‖rieszKernel α (w.1 - y'.1) -
            regularisedKernel α χ R (w.1 - y'.1)‖) *
          ENNReal.ofReal (flatWeight f t w) :=
          mul_le_mul_of_nonneg_right h1 bot_le
      _ = ENNReal.ofReal ‖velocityScore f t w‖ *
          (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
            regularisedKernel α χ R (w.1 - y'.1)‖ *
            ENNReal.ofReal (flatWeight f t w)) := by
          rw [ENNReal.ofReal_mul (norm_nonneg _)]
          ring
  have hconv : ∫⁻ w : Phase,
      ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
        pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
        ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤
      ENNReal.ofReal Cder *
        ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
            regularisedKernel α χ R (w.1 - y'.1)‖ ∂(volume : Measure Phase) := by
    have hconvraw : ∫⁻ w : Phase,
        ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
          pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
          ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t) ≤
        ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
          (ENNReal.ofReal ‖velocityScore f t w‖ *
            (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                regularisedKernel α χ R (w.1 - y'.1)‖ *
              ENNReal.ofReal (flatWeight f t w))) ∂(volume : Measure Phase) := by
      calc ∫⁻ w : Phase,
            ‖pulledBackKernel α f D.Φ t (D.Φ 0 t w) z' -
              pr_farK α f D.Φ χ R t (D.Φ 0 t w) z'‖ₑ *
              ENNReal.ofReal (flatWeight f t w) ∂(vlasovMeasure f t)
          ≤ ∫⁻ w : Phase, ENNReal.ofReal ‖velocityScore f t w‖ *
              (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                  regularisedKernel α χ R (w.1 - y'.1)‖ *
                ENNReal.ofReal (flatWeight f t w)) ∂(vlasovMeasure f t) :=
            lintegral_mono hstep
        _ = ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
              (ENNReal.ofReal ‖velocityScore f t w‖ *
                (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                    regularisedKernel α χ R (w.1 - y'.1)‖ *
                  ENNReal.ofReal (flatWeight f t w))) ∂(volume : Measure Phase) := by
            unfold vlasovMeasure
            have hmeas_inner : Measurable (fun w : Phase =>
                ENNReal.ofReal ‖velocityScore f t w‖ *
                  (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                      regularisedKernel α χ R (w.1 - y'.1)‖ *
                    ENNReal.ofReal (flatWeight f t w))) := by
              have hscore_meas : Measurable (fun w : Phase =>
                  ENNReal.ofReal ‖velocityScore f t w‖) :=
                ENNReal.measurable_ofReal.comp (flat_score_measurable h ht).norm
              have hGmeas : Measurable (fun w : Phase =>
                  ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                    regularisedKernel α χ R (w.1 - y'.1)‖) := by
                have h1 : Measurable (fun w : Phase => rieszKernel α (w.1 - y'.1)) :=
                  (pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)
                have h2 : Measurable (fun w : Phase =>
                    regularisedKernel α χ R (w.1 - y'.1)) :=
                  (pr_regKernel_continuous hα hχ hR).measurable.comp
                    (measurable_fst.sub measurable_const)
                exact ENNReal.measurable_ofReal.comp (h1.sub h2).norm
              have hWmeas : Measurable (fun w : Phase => flatWeight f t w) :=
                flatWeight_measurable t (h.schwartz.contDiff t ht).continuous
              exact hscore_meas.mul (hGmeas.mul (ENNReal.measurable_ofReal.comp hWmeas))
            exact lintegral_withDensity_eq_lintegral_mul _ (flat_density_measurable h ht) hmeas_inner
    refine hconvraw.trans ?_
    have hpoint : ∀ w : Phase, ENNReal.ofReal (f t w) *
        (ENNReal.ofReal ‖velocityScore f t w‖ *
          (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
              regularisedKernel α χ R (w.1 - y'.1)‖ *
            ENNReal.ofReal (flatWeight f t w))) ≤
        ENNReal.ofReal Cder *
          (ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
              regularisedKernel α χ R (w.1 - y'.1)‖) := by
      intro w
      have hnnf := h.nonnegative t ht w
      have hsw := flat_score_weight_pointwise h ht w (hCderb' t ht w)
      calc ENNReal.ofReal (f t w) *
            (ENNReal.ofReal ‖velocityScore f t w‖ *
              (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                  regularisedKernel α χ R (w.1 - y'.1)‖ *
                ENNReal.ofReal (flatWeight f t w)))
          = ENNReal.ofReal (f t w * ‖velocityScore f t w‖ * flatWeight f t w) *
              ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                regularisedKernel α χ R (w.1 - y'.1)‖ := by
            have h1 : ENNReal.ofReal (f t w * ‖velocityScore f t w‖ * flatWeight f t w) =
                ENNReal.ofReal (f t w) * ENNReal.ofReal ‖velocityScore f t w‖ *
                  ENNReal.ofReal (flatWeight f t w) := by
              rw [ENNReal.ofReal_mul (mul_nonneg hnnf (norm_nonneg _)),
                ENNReal.ofReal_mul hnnf]
            rw [h1]
            ring
        _ ≤ ENNReal.ofReal (Cder * (f t w) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                regularisedKernel α χ R (w.1 - y'.1)‖ :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hsw) bot_le
        _ = ENNReal.ofReal Cder *
              (ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
                ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                  regularisedKernel α χ R (w.1 - y'.1)‖) := by
            rw [ENNReal.ofReal_mul hCder0]
            ring
    calc ∫⁻ w : Phase, ENNReal.ofReal (f t w) *
          (ENNReal.ofReal ‖velocityScore f t w‖ *
            (ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                regularisedKernel α χ R (w.1 - y'.1)‖ *
              ENNReal.ofReal (flatWeight f t w))) ∂(volume : Measure Phase)
        ≤ ∫⁻ w : Phase, ENNReal.ofReal Cder *
            (ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                regularisedKernel α χ R (w.1 - y'.1)‖) ∂(volume : Measure Phase) :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal Cder *
            ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
              ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
                regularisedKernel α χ R (w.1 - y'.1)‖ ∂(volume : Measure Phase) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hkernel := hCCb R hR t ht y'.1
  have hfinal1 : ENNReal.ofReal Cder *
      ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
          regularisedKernel α χ R (w.1 - y'.1)‖ ∂(volume : Measure Phase) ≤
      ENNReal.ofReal (Cder * CC) * pr_tailN α R := by
    have hkernel' : ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
          regularisedKernel α χ R (w.1 - y'.1)‖ ∂(volume : Measure Phase) ≤
        ENNReal.ofReal CC * pr_tailN α R := by
      rw [show (fun w : Phase => ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
          ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
            regularisedKernel α χ R (w.1 - y'.1)‖) =
          fun w : Phase => ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
            regularisedKernel α χ R (w.1 - y'.1)‖ *
            ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) from by
            funext w; ring]
      exact hkernel
    calc ENNReal.ofReal Cder *
          ∫⁻ w : Phase, ENNReal.ofReal ((f t w) ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ‖rieszKernel α (w.1 - y'.1) -
              regularisedKernel α χ R (w.1 - y'.1)‖ ∂(volume : Measure Phase)
        ≤ ENNReal.ofReal Cder * (ENNReal.ofReal CC * pr_tailN α R) :=
          mul_le_mul_of_nonneg_left hkernel' bot_le
      _ = ENNReal.ofReal (Cder * CC) * pr_tailN α R := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCder0]
  refine hconv.trans hfinal1 |>.trans ?_
  have hwle : c0 ≤ flatWeight f t y' := hc0b t ht y'
  have hyw : flatWeight f t y' = flatWeight f 0 z' := by
    unfold flatWeight
    rw [D.density_forward t ht z']
  have hmul : Ccol * c0 = Cder * CC := by
    dsimp [Ccol]
    field_simp [ne_of_gt hc0pos]
  have hconst_le : Cder * CC ≤ Ccol * flatWeight f t y' := by
    calc Cder * CC = Ccol * c0 := hmul.symm
      _ ≤ Ccol * flatWeight f t y' := mul_le_mul_of_nonneg_left hwle hCcol0
  have hle_enn : ENNReal.ofReal (Cder * CC) ≤
      ENNReal.ofReal Ccol * ENNReal.ofReal (flatWeight f t y') := by
    rw [← ENNReal.ofReal_mul hCcol0]
    exact ENNReal.ofReal_le_ofReal hconst_le
  calc ENNReal.ofReal (Cder * CC) * pr_tailN α R
      ≤ (ENNReal.ofReal Ccol * ENNReal.ofReal (flatWeight f t y')) * pr_tailN α R :=
        mul_le_mul_of_nonneg_right hle_enn bot_le
    _ = ENNReal.ofReal Ccol * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z') := by
        rw [hyw]
        ring

/-- Combined weighted Schur bounds for the near kernel. -/
theorem flat_near_weighted_schur_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 0 < R → ∀ t ∈ profileTimeInterval T,
      (∀ z : Phase,
        ∫⁻ z' : Phase,
          ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal C * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z)) ∧
      (∀ z' : Phase,
        ∫⁻ z : Phase,
          ‖pulledBackKernel α f D.Φ t z z' - pr_farK α f D.Φ χ R t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal C * pr_tailN α R * ENNReal.ofReal (flatWeight f 0 z')) := by
  obtain ⟨Cr, hCr0, hCrb⟩ := flat_near_weighted_row_bound h hα D hχ
  obtain ⟨Cc, hCc0, hCcb⟩ := flat_near_weighted_col_bound h hα D hχ
  refine ⟨max Cr Cc, le_max_of_le_left hCr0, fun R hR t ht => ⟨fun z => ?_, fun z' => ?_⟩⟩
  · refine (hCrb R hR t ht z).trans ?_
    have hle : ENNReal.ofReal Cr ≤ ENNReal.ofReal (max Cr Cc) :=
      ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle bot_le) bot_le
  · refine (hCcb R hR t ht z').trans ?_
    have hle : ENNReal.ofReal Cc ≤ ENNReal.ofReal (max Cr Cc) :=
      ENNReal.ofReal_le_ofReal (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle bot_le) bot_le

end RieszChaos.FlatM4
