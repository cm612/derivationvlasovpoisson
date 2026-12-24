module

public import RieszChaos.Setting.C2Profile
public import RieszChaos.ProofsB.Schatten4Bridge
public import RieszChaos.ProofsB.RieszFlowPotential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Hilbert--Schmidt endpoint majorant for the composition kernel

The endpoint composition majorant `C(1 + |x - x'|^{-1})` is pulled back to
the fixed initial Vlasov frame.  This file proves that it is a
Hilbert--Schmidt kernel against `vlasovMeasure f s` and against
`vlasovMeasure f 0`, with a uniform kernel norm bound, from the
`BaseProfile` density decay.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

/-! ## Basic BaseProfile density facts -/

/-- Measurability of the density `ENNReal.ofReal (f t z)`. -/
lemma base_density_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  (h.contDiff_two t ht).continuous.measurable.ennreal_ofReal

/-- Integral against `vlasovMeasure f t` as a phase-space volume integral. -/
theorem base_vlasov_integral {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (base_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (h.positive t ht z).le]

/-- Uniform `L∞` bound on the spatial marginal `ρ_t` of a `BaseProfile`. -/
lemma exists_spatialDensity_uniform_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ M := by
  obtain ⟨C, hC, hbound⟩ := schwartz_value_bound h
  have hI : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  let I : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨C * I, mul_nonneg hC hI0, fun t ht x => ?_⟩
  have hint := h.classical.spatialDensity_integrable t ht x
  have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
    intro v
    have h1 := hbound t ht (x, v)
    have h2 := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 4)
    calc ‖f t (x, v)‖ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h1
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left h2 hC
  calc |spatialDensity f t x| = ‖spatialDensity f t x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ v : Pos, ‖f t (x, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) :=
        integral_mono hint.norm (hI.const_mul C) hpt
    _ = C * I := by rw [integral_const_mul]

/-- If `vlasovMeasure f s` is a probability measure, the spatial marginal has
mass one. -/
lemma spatialDensity_integral_eq_one_of_prob {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hprob : IsProbabilityMeasure (vlasovMeasure f s)) :
    ∫ x : Pos, spatialDensity f s x = 1 := by
  have hf_int : Integrable (f s) (volume : Measure Phase) := h.classical.integrable s hs
  have hρ_int : Integrable (spatialDensity f s) (volume : Measure Pos) := by
    obtain ⟨W, C, hC, hWint, hρbound, hρint⟩ := exists_spatialMajorant h
    exact hρint s hs
  have hprod_int : Integrable (fun z : Phase => f s z)
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rwa [← Measure.volume_eq_prod (Pos) (Pos)]
  have hfub : (∫ x : Pos, spatialDensity f s x) =
      ∫ z : Phase, f s z ∂(volume : Measure Phase) := by
    calc ∫ x : Pos, spatialDensity f s x
        = ∫ x : Pos, ∫ v : Pos, f s (x, v) := rfl
      _ = ∫ z : Phase, f s z ∂((volume : Measure Pos).prod (volume : Measure Pos)) :=
          (integral_prod (fun z : Phase => f s z) hprod_int).symm
      _ = ∫ z : Phase, f s z ∂(volume : Measure Phase) := by
          rw [Measure.volume_eq_prod (Pos) (Pos)]
  rw [hfub]
  have hlin : ∫⁻ z : Phase, ENNReal.ofReal (f s z) ∂(volume : Measure Phase) = 1 := by
    have huniv : (vlasovMeasure f s) Set.univ = 1 := measure_univ
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    simpa using huniv
  have hnonneg : 0 ≤ᵐ[volume] f s :=
    Filter.Eventually.of_forall fun z => (h.positive s hs z).le
  have hof : ENNReal.ofReal (∫ z : Phase, f s z ∂(volume : Measure Phase)) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int hnonneg, hlin]
  exact ENNReal.ofReal_eq_one.mp hof

/-! ## The radial `|x|^{-2}` ball integral in `ℝ³` -/

/-- The `|x|^{-2}` integral over the unit ball in `ℝ³` is `4π`, by radial
integration and translation invariance. -/
lemma integral_ball_norm_rpow_neg_two (x : Pos) :
    ∫ y in Metric.ball x 1, ‖x - y‖ ^ (-(2 : ℝ)) = 4 * Real.pi := by
  have hmp : MeasurePreserving (fun y : Pos => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have emb : MeasurableEmbedding (fun y : Pos => x - y) :=
    (Homeomorph.subLeft x).measurableEmbedding
  have hpre : (fun y : Pos => x - y) ⁻¹' (Metric.ball (0 : Pos) 1) = Metric.ball x 1 := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have h := hmp.setIntegral_preimage_emb emb (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))
    (Metric.ball (0 : Pos) 1)
  rw [hpre] at h
  rw [h, CoulombCutoff.integral_rpow_norm_ball (s := 2) (by norm_num) one_pos]
  norm_num

/-- The translated `|x - y|^{-2}` is integrable on the unit ball around `x`. -/
lemma integrableOn_ball_shift_norm_rpow_neg_two (x : Pos) :
    IntegrableOn (fun y : Pos => ‖x - y‖ ^ (-(2 : ℝ))) (Metric.ball x 1) volume := by
  have hOn : IntegrableOn (fun z : Pos => ‖z‖ ^ (-(2 : ℝ)))
      (Metric.ball (0 : Pos) 1) volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := 2) (by norm_num) one_pos
  have hqI : Integrable (Set.indicator (Metric.ball (0 : Pos) 1)
      (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hOn
  have hshift := hqI.comp_sub_right x
  have hEq : (fun t : Pos => Set.indicator (Metric.ball (0 : Pos) 1)
      (fun u : Pos => ‖u‖ ^ (-(2 : ℝ))) (t - x)) =
      Set.indicator (Metric.ball x 1) (fun t : Pos => ‖x - t‖ ^ (-(2 : ℝ))) := by
    funext t
    by_cases ht : t ∈ Metric.ball x 1
    · have htx : t - x ∈ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using ht
      rw [Set.indicator_of_mem htx, Set.indicator_of_mem ht]
      rw [show x - t = -(t - x) by abel, norm_neg]
    · have htx : t - x ∉ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using ht
      rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem ht]
  rw [hEq] at hshift
  exact (integrable_indicator_iff measurableSet_ball).1 hshift

/-- A fixed chosen uniform `L∞` bound on the spatial marginals of a
`BaseProfile`. -/
noncomputable def spatialDensityUniformBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) : ℝ :=
  Classical.choose (exists_spatialDensity_uniform_bound h)

lemma spatialDensityUniformBound_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) : 0 ≤ spatialDensityUniformBound h :=
  (Classical.choose_spec (exists_spatialDensity_uniform_bound h)).1

lemma spatialDensity_abs_le_uniformBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) :
    ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ spatialDensityUniformBound h :=
  (Classical.choose_spec (exists_spatialDensity_uniform_bound h)).2

/-- For a `BaseProfile` spatial marginal `ρ_s`, the weighted singular integral
`y ↦ ρ_s(y) |x - y|^{-2}` is integrable and bounded uniformly in `x`. -/
lemma spatialDensity_rpow_neg_two_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hprob : IsProbabilityMeasure (vlasovMeasure f s)) :
    ∃ C2 : ℝ, 0 ≤ C2 ∧ C2 = spatialDensityUniformBound h * (4 * Real.pi) + 1 ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
          spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ))) volume) ∧
      (∀ x : Pos, ∫ y : Pos,
          spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ)) ≤ C2) := by
  let M : ℝ := spatialDensityUniformBound h
  have hM0 : 0 ≤ M := spatialDensityUniformBound_nonneg h
  have hM : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ M := spatialDensity_abs_le_uniformBound h
  have hM' : ∀ y : Pos, spatialDensity f s y ≤ M := fun y =>
    (le_abs_self _).trans (hM s hs y)
  have hρ0 : ∀ y : Pos, 0 ≤ spatialDensity f s y := fun y =>
    integral_nonneg fun v => (h.positive s hs (y, v)).le
  have hρint : Integrable (spatialDensity f s) (volume : Measure Pos) := by
    obtain ⟨W, C, hC, hWint, hρbound, hρint⟩ := exists_spatialMajorant h
    exact hρint s hs
  have hρmass : (∫ y : Pos, spatialDensity f s y) = 1 :=
    spatialDensity_integral_eq_one_of_prob h hs hprob
  -- local ball integrability and its exact integral
  let B : Pos → Set Pos := fun x => Metric.ball x 1
  have hBallInt : ∀ x : Pos, IntegrableOn
      (fun y : Pos => ‖x - y‖ ^ (-(2 : ℝ))) (B x) volume := fun x =>
    integrableOn_ball_shift_norm_rpow_neg_two x
  have hBallVal : ∀ x : Pos,
      (∫ y in B x, ‖x - y‖ ^ (-(2 : ℝ))) = 4 * Real.pi := fun x => by
    simpa [B] using integral_ball_norm_rpow_neg_two x
  -- global integrand upper bound
  let C2 : ℝ := M * (4 * Real.pi) + 1
  have hC20 : 0 ≤ C2 := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  refine ⟨C2, hC20, rfl, ?_, ?_⟩
  · intro x
    let q : Pos → ℝ := Set.indicator (B x) (fun y : Pos => ‖x - y‖ ^ (-(2 : ℝ)))
    have hq_int : Integrable q volume :=
      (integrable_indicator_iff measurableSet_ball).mpr (hBallInt x)
    have hq0 : ∀ y, 0 ≤ q y := fun y => by
      by_cases hy : y ∈ B x
      · simp [q, Set.indicator_of_mem hy, Real.rpow_nonneg (norm_nonneg _) _]
      · simp [q, Set.indicator_of_notMem hy]
    let H : Pos → ℝ := fun y => M * q y + spatialDensity f s y
    have hH_int : Integrable H volume := (hq_int.const_mul M).add hρint
    have hH0 : ∀ y, 0 ≤ H y := fun y =>
      add_nonneg (mul_nonneg hM0 (hq0 y)) (hρ0 y)
    have hg_meas : AEStronglyMeasurable
        (fun y : Pos => spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ))) volume := by
      have hρcont : Continuous (fun y : Pos => spatialDensity f s y) :=
        spatialDensity_continuous h hs
      have hn : Measurable (fun y : Pos => ‖x - y‖ ^ (-(2 : ℝ))) :=
        ((continuous_const.sub continuous_id).norm.measurable).pow_const _
      exact (hρcont.measurable.mul hn).aestronglyMeasurable
    have hg_le : ∀ y : Pos,
        ‖spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ))‖ ≤ H y := by
      intro y
      have hgy0 : 0 ≤ spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ)) :=
        mul_nonneg (hρ0 y) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hgy0]
      by_cases hy : y ∈ B x
      · have hqy : q y = ‖x - y‖ ^ (-(2 : ℝ)) := by simp [q, Set.indicator_of_mem hy]
        have h1 : spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ)) ≤
            M * ‖x - y‖ ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hM' y) (Real.rpow_nonneg (norm_nonneg _) _)
        have h2 : M * ‖x - y‖ ^ (-(2 : ℝ)) ≤ H y := by
          dsimp [H]
          rw [hqy]
          linarith [hρ0 y]
        exact h1.trans h2
      · have hqy : q y = 0 := by simp [q, Set.indicator_of_notMem hy]
        have hdist : 1 ≤ ‖x - y‖ := by
          have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
          have hde : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
          rw [hde] at hnot
          exact le_of_not_gt hnot
        have hpow_le : ‖x - y‖ ^ (-(2 : ℝ)) ≤ 1 := by
          have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le zero_lt_one hdist
          exact Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
        calc spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ))
            ≤ spatialDensity f s y * 1 :=
              mul_le_mul_of_nonneg_left hpow_le (hρ0 y)
          _ = spatialDensity f s y := mul_one _
          _ ≤ H y := by dsimp [H]; rw [hqy]; linarith [mul_nonneg hM0 (hq0 y)]
    exact Integrable.mono' hH_int hg_meas
      (Filter.Eventually.of_forall fun y => hg_le y)
  · intro x
    let g : Pos → ℝ := fun y => spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ))
    have hg_int : Integrable g volume := (by
      -- reuse the previous argument for this `x`
      let q : Pos → ℝ := Set.indicator (B x) (fun y : Pos => ‖x - y‖ ^ (-(2 : ℝ)))
      have hq_int : Integrable q volume :=
        (integrable_indicator_iff measurableSet_ball).mpr (hBallInt x)
      have hq0 : ∀ y, 0 ≤ q y := fun y => by
        by_cases hy : y ∈ B x
        · simp [q, Set.indicator_of_mem hy, Real.rpow_nonneg (norm_nonneg _) _]
        · simp [q, Set.indicator_of_notMem hy]
      let H : Pos → ℝ := fun y => M * q y + spatialDensity f s y
      have hH_int : Integrable H volume := (hq_int.const_mul M).add hρint
      have hg_meas : AEStronglyMeasurable g volume := by
        have hρcont : Continuous (fun y : Pos => spatialDensity f s y) :=
          spatialDensity_continuous h hs
        have hn : Measurable (fun y : Pos => ‖x - y‖ ^ (-(2 : ℝ))) :=
          ((continuous_const.sub continuous_id).norm.measurable).pow_const _
        exact (hρcont.measurable.mul hn).aestronglyMeasurable
      refine Integrable.mono' hH_int hg_meas (Filter.Eventually.of_forall fun y => ?_)
      have hgy0 : 0 ≤ g y := mul_nonneg (hρ0 y) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hgy0]
      by_cases hy : y ∈ B x
      · have hqy : q y = ‖x - y‖ ^ (-(2 : ℝ)) := by simp [q, Set.indicator_of_mem hy]
        have h1 : g y ≤ M * ‖x - y‖ ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hM' y) (Real.rpow_nonneg (norm_nonneg _) _)
        have h2 : M * ‖x - y‖ ^ (-(2 : ℝ)) ≤ H y := by dsimp [H]; rw [hqy]; linarith [hρ0 y]
        exact h1.trans h2
      · have hqy : q y = 0 := by simp [q, Set.indicator_of_notMem hy]
        have hdist : 1 ≤ ‖x - y‖ := by
          have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
          have hde : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
          rw [hde] at hnot
          exact le_of_not_gt hnot
        have hpow_le : ‖x - y‖ ^ (-(2 : ℝ)) ≤ 1 := by
          have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le zero_lt_one hdist
          exact Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
        calc g y ≤ spatialDensity f s y * 1 :=
              mul_le_mul_of_nonneg_left hpow_le (hρ0 y)
          _ = spatialDensity f s y := mul_one _
          _ ≤ H y := by dsimp [H]; rw [hqy]; linarith [mul_nonneg hM0 (hq0 y)]
      )
    -- split at `B x`
    have hBmeas : MeasurableSet (B x) := measurableSet_ball
    have hsplit := integral_add_compl (μ := volume) hBmeas hg_int
    have hmonoB : (∫ y in B x, g y) ≤ ∫ y in B x, M * ‖x - y‖ ^ (-(2 : ℝ)) := by
      refine setIntegral_mono_on hg_int.integrableOn
        ((hBallInt x).const_mul M) hBmeas ?_
      intro y hy
      exact mul_le_mul_of_nonneg_right (hM' y) (Real.rpow_nonneg (norm_nonneg _) _)
    have hmonoBc : (∫ y in (B x)ᶜ, g y) ≤ ∫ y in (B x)ᶜ, spatialDensity f s y := by
      refine setIntegral_mono_on hg_int.integrableOn hρint.integrableOn
        hBmeas.compl ?_
      intro y hy
      have hdist : 1 ≤ ‖x - y‖ := by
        have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
        have hde : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
        rw [hde] at hnot
        exact le_of_not_gt hnot
      have hpow_le : ‖x - y‖ ^ (-(2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
      calc g y ≤ spatialDensity f s y * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (hρ0 y)
        _ = spatialDensity f s y := mul_one _
    have hBval : (∫ y in B x, M * ‖x - y‖ ^ (-(2 : ℝ))) = M * (4 * Real.pi) := by
      rw [integral_const_mul, hBallVal x]
    have hBc_le : (∫ y in (B x)ᶜ, spatialDensity f s y) ≤ 1 := by
      rw [← hρmass]
      exact setIntegral_le_integral hρint (Filter.Eventually.of_forall hρ0)
    have hBle : (∫ y in B x, g y) ≤ M * (4 * Real.pi) :=
      hmonoB.trans (le_of_eq hBval)
    have hBcle : (∫ y in (B x)ᶜ, g y) ≤ 1 := hmonoBc.trans hBc_le
    calc (∫ y : Pos, g y)
        = (∫ y in B x, g y) + (∫ y in (B x)ᶜ, g y) := hsplit.symm
      _ ≤ M * (4 * Real.pi) + 1 := add_le_add hBle hBcle
      _ = C2 := rfl

/-- Elementary pointwise comparison `(1 + r⁻¹)^2 ≤ 4 (1 + r⁻²)` for `r ≥ 0`. -/
lemma one_add_rpow_neg_one_sq_le (r : ℝ) (hr : 0 ≤ r) :
    (1 + r ^ (-(1 : ℝ))) ^ 2 ≤ 4 * (1 + r ^ (-(2 : ℝ))) := by
  by_cases hr0 : r = 0
  · subst r
    have h1 : (0 : ℝ) ^ (-(1 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    have h2 : (0 : ℝ) ^ (-(2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    rw [h1, h2]
    norm_num
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have h1 : r ^ (-(1 : ℝ)) = r⁻¹ := by
      rw [Real.rpow_neg hpos.le, Real.rpow_one]
    have h2 : r ^ (-(2 : ℝ)) = (r⁻¹) ^ 2 := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
        Real.rpow_natCast, inv_pow]
    rw [h1, h2]
    nlinarith [sq_nonneg (3 * r⁻¹ - 1)]

/-- The squared endpoint kernel is integrable against the product of a
`BaseProfile` spatial marginal, with a uniform bound. -/
lemma spatialDensity_endpoint_sq_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hprob : IsProbabilityMeasure (vlasovMeasure f s)) :
    ∃ D : ℝ, 0 ≤ D ∧
      Integrable (fun p : Pos × Pos =>
        spatialDensity f s p.1 * spatialDensity f s p.2 *
          (1 + ‖p.1 - p.2‖ ^ (-(1 : ℝ))) ^ 2)
        ((volume : Measure Pos).prod (volume : Measure Pos)) ∧
      (∫ p : Pos × Pos,
        spatialDensity f s p.1 * spatialDensity f s p.2 *
          (1 + ‖p.1 - p.2‖ ^ (-(1 : ℝ))) ^ 2) ≤ D := by
  obtain ⟨C2, hC20, _, hconv_int, hconv_bound⟩ :=
    spatialDensity_rpow_neg_two_bound h hs hprob
  obtain ⟨M, hM0, hM⟩ := exists_spatialDensity_uniform_bound h
  have hM' : ∀ y : Pos, spatialDensity f s y ≤ M := fun y =>
    (le_abs_self _).trans (hM s hs y)
  have hρ0 : ∀ y : Pos, 0 ≤ spatialDensity f s y := fun y =>
    integral_nonneg fun v => (h.positive s hs (y, v)).le
  have hρint : Integrable (spatialDensity f s) (volume : Measure Pos) := by
    obtain ⟨W, C, hC, hWint, hρbound, hρint⟩ := exists_spatialMajorant h
    exact hρint s hs
  have hρmass : (∫ y : Pos, spatialDensity f s y) = 1 :=
    spatialDensity_integral_eq_one_of_prob h hs hprob
  let ρ : Pos → ℝ := spatialDensity f s
  let rpow1 : Pos × Pos → ℝ := fun p => (1 + ‖p.1 - p.2‖ ^ (-(1 : ℝ))) ^ 2
  let rpow2 : Pos × Pos → ℝ := fun p => 1 + ‖p.1 - p.2‖ ^ (-(2 : ℝ))
  have hrpow1_meas : Measurable rpow1 := by
    have hnorm : Measurable (fun p : Pos × Pos => ‖p.1 - p.2‖) :=
      ((continuous_fst.sub continuous_snd).norm).measurable
    exact (measurable_const.add (hnorm.pow_const _)).pow_const 2
  have hrpow2_meas : Measurable rpow2 := by
    have hnorm : Measurable (fun p : Pos × Pos => ‖p.1 - p.2‖) :=
      ((continuous_fst.sub continuous_snd).norm).measurable
    exact measurable_const.add (hnorm.pow_const _)
  have hρ_meas : Measurable (fun x : Pos => ρ x) :=
    (spatialDensity_continuous h hs).measurable
  have hF1_meas : AEStronglyMeasurable
      (fun p : Pos × Pos => ρ p.1 * ρ p.2 * rpow1 p) 
      ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    ((hρ_meas.comp measurable_fst).mul (hρ_meas.comp measurable_snd)).mul
      hrpow1_meas |>.aestronglyMeasurable
  have hF2_meas : AEStronglyMeasurable
      (fun p : Pos × Pos => ρ p.1 * ρ p.2 * rpow2 p)
      ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    ((hρ_meas.comp measurable_fst).mul (hρ_meas.comp measurable_snd)).mul
      hrpow2_meas |>.aestronglyMeasurable
  -- integrability of the `rpow2` product
  have hF2_int : Integrable (fun p : Pos × Pos => ρ p.1 * ρ p.2 * rpow2 p)
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    refine (integrable_prod_iff hF2_meas).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      have hslice_meas : AEStronglyMeasurable
          (fun y : Pos => ρ x * ρ y * rpow2 (x, y)) (volume : Measure Pos) := by
        have h1 : Measurable (fun y : Pos => ρ x * ρ y) :=
          measurable_const.mul hρ_meas
        have h2 : Measurable (fun y : Pos => rpow2 (x, y)) :=
          hrpow2_meas.comp (measurable_const.prodMk measurable_id)
        exact (h1.mul h2).aestronglyMeasurable
      have hmaj : Integrable (fun y : Pos =>
          4 * ρ x * (ρ y + ρ y * ‖x - y‖ ^ (-(2 : ℝ)))) volume := by
        have h1 : Integrable (fun y : Pos => 4 * ρ x * ρ y) volume :=
          hρint.const_mul (4 * ρ x)
        have h2 : Integrable (fun y : Pos =>
            4 * ρ x * (ρ y * ‖x - y‖ ^ (-(2 : ℝ)))) volume :=
          (hconv_int x).const_mul (4 * ρ x)
        exact (h1.add h2).congr (Filter.Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)
      refine Integrable.mono' hmaj hslice_meas (Filter.Eventually.of_forall fun y => ?_)
      have hρx0 : 0 ≤ ρ x := hρ0 x
      have hρy0 : 0 ≤ ρ y := hρ0 y
      have hgy0 : 0 ≤ ‖x - y‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have hnn : 0 ≤ ρ x * ρ y * rpow2 (x, y) := by
        dsimp [rpow2]; positivity
      have hnorm_eq : ‖ρ x * ρ y * rpow2 (x, y)‖ =
          ρ x * ρ y * (1 + ‖x - y‖ ^ (-(2 : ℝ))) := by
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hnorm_eq]
      have hprod : 0 ≤ ρ x * ρ y := mul_nonneg hρx0 hρy0
      have hprod_r : 0 ≤ ρ x * ρ y * ‖x - y‖ ^ (-(2 : ℝ)) := mul_nonneg hprod hgy0
      calc ρ x * ρ y * (1 + ‖x - y‖ ^ (-(2 : ℝ)))
          = ρ x * ρ y + ρ x * ρ y * ‖x - y‖ ^ (-(2 : ℝ)) := by ring
        _ ≤ 4 * (ρ x * ρ y) + 4 * (ρ x * ρ y * ‖x - y‖ ^ (-(2 : ℝ))) := by
            linarith
        _ = 4 * ρ x * (ρ y + ρ y * ‖x - y‖ ^ (-(2 : ℝ))) := by ring
    · -- outer integral bound for the norm of the integrand
      have hnnF2 : ∀ x y : Pos, 0 ≤ ρ x * ρ y * rpow2 (x, y) := by
        intro x y
        dsimp [rpow2]
        have h1 := hρ0 x
        have h2 := hρ0 y
        have h3 : 0 ≤ ‖x - y‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
        positivity
      have hslice_norm_eq : ∀ x : Pos,
          (∫ y : Pos, ‖ρ x * ρ y * rpow2 (x, y)‖) =
            ρ x * (∫ y : Pos, ρ y * rpow2 (x, y)) := by
        intro x
        have hEq : (fun y : Pos => ‖ρ x * ρ y * rpow2 (x, y)‖) =
            fun y : Pos => ρ x * (ρ y * rpow2 (x, y)) := by
          funext y
          rw [Real.norm_eq_abs, abs_of_nonneg (hnnF2 x y)]
          ring
        rw [hEq, integral_const_mul]
      have hinner_bound : ∀ x : Pos,
          (∫ y : Pos, ρ y * rpow2 (x, y)) ≤ 1 + C2 := by
        intro x
        dsimp [rpow2]
        have hrewrite : (fun y : Pos => ρ y * (1 + ‖x - y‖ ^ (-(2 : ℝ)))) =
            fun y : Pos => ρ y + ρ y * ‖x - y‖ ^ (-(2 : ℝ)) := by
          funext y; ring
        rw [hrewrite, integral_add hρint (hconv_int x), hρmass]
        have hb : (∫ y : Pos, ρ y * ‖x - y‖ ^ (-(2 : ℝ))) ≤ C2 := by
          simpa [ρ] using hconv_bound x
        linarith
      have houter_meas : AEStronglyMeasurable
          (fun x : Pos => ∫ y : Pos, ‖ρ x * ρ y * rpow2 (x, y)‖) (volume : Measure Pos) :=
        hF2_meas.norm.integral_prod_right' (ν := volume)
      have houter_nonneg : ∀ x : Pos,
          0 ≤ ∫ y : Pos, ‖ρ x * ρ y * rpow2 (x, y)‖ := fun x =>
        integral_nonneg fun y => norm_nonneg _
      have houter_int : Integrable
          (fun x : Pos => ∫ y : Pos, ‖ρ x * ρ y * rpow2 (x, y)‖) volume := by
        refine Integrable.mono' (hρint.mul_const (1 + C2)) houter_meas
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (houter_nonneg x)]
        rw [hslice_norm_eq x]
        exact mul_le_mul_of_nonneg_left (hinner_bound x) (hρ0 x)
      exact houter_int
  have hF2_integral_le : (∫ p : Pos × Pos, ρ p.1 * ρ p.2 * rpow2 p) ≤ 1 + C2 := by
    change (∫ p : Pos × Pos, ρ p.1 * ρ p.2 * rpow2 p
      ∂((volume : Measure Pos).prod (volume : Measure Pos))) ≤ 1 + C2
    rw [integral_prod _ hF2_int]
    have hslice_eq : ∀ x : Pos,
        (∫ y : Pos, ρ x * ρ y * rpow2 (x, y)) =
          ρ x * (∫ y : Pos, ρ y * rpow2 (x, y)) := by
      intro x
      have hEq : (fun y : Pos => ρ x * ρ y * rpow2 (x, y)) =
          fun y : Pos => ρ x * (ρ y * rpow2 (x, y)) := by
        funext y; ring
      rw [hEq, integral_const_mul]
    have hinner_bound : ∀ x : Pos,
        (∫ y : Pos, ρ y * rpow2 (x, y)) ≤ 1 + C2 := by
      intro x
      dsimp [rpow2]
      have hrewrite : (fun y : Pos => ρ y * (1 + ‖x - y‖ ^ (-(2 : ℝ)))) =
          fun y : Pos => ρ y + ρ y * ‖x - y‖ ^ (-(2 : ℝ)) := by
        funext y; ring
      rw [hrewrite, integral_add hρint (hconv_int x), hρmass]
      have hb : (∫ y : Pos, ρ y * ‖x - y‖ ^ (-(2 : ℝ))) ≤ C2 := by
        simpa [ρ] using hconv_bound x
      linarith
    have hleft_meas' : AEStronglyMeasurable
        (fun x : Pos => ρ x * (∫ y : Pos, ρ y * rpow2 (x, y))) (volume : Measure Pos) := by
      have hleft_meas : AEStronglyMeasurable
          (fun x : Pos => ∫ y : Pos, ρ x * ρ y * rpow2 (x, y)) (volume : Measure Pos) :=
        hF2_meas.integral_prod_right' (ν := volume)
      refine hleft_meas.congr (Filter.Eventually.of_forall fun x => ?_)
      exact hslice_eq x
    have hleft_nonneg : ∀ x : Pos,
        0 ≤ ρ x * (∫ y : Pos, ρ y * rpow2 (x, y)) := fun x =>
      mul_nonneg (hρ0 x) (integral_nonneg fun y => by
        dsimp [rpow2]
        have h1 : 0 ≤ ρ y := hρ0 y
        have h2 : 0 ≤ ‖x - y‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
        positivity)
    have hleft_int : Integrable
        (fun x : Pos => ρ x * (∫ y : Pos, ρ y * rpow2 (x, y))) volume := by
      refine Integrable.mono' (hρint.mul_const (1 + C2)) hleft_meas'
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hleft_nonneg x)]
      exact mul_le_mul_of_nonneg_left (hinner_bound x) (hρ0 x)
    calc (∫ x : Pos, ∫ y : Pos, ρ x * ρ y * rpow2 (x, y))
        = ∫ x : Pos, ρ x * (∫ y : Pos, ρ y * rpow2 (x, y)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => hslice_eq x)
      _ ≤ ∫ x : Pos, ρ x * (1 + C2) := by
          exact integral_mono hleft_int (hρint.mul_const (1 + C2))
            (fun x => mul_le_mul_of_nonneg_left (hinner_bound x) (hρ0 x))
      _ = 1 + C2 := by
          rw [integral_mul_const, hρmass, one_mul]
  -- integrability and bound for the endpoint square kernel
  have hF1_le_F2 : ∀ p : Pos × Pos,
      ρ p.1 * ρ p.2 * rpow1 p ≤ 4 * (ρ p.1 * ρ p.2 * rpow2 p) := by
    intro p
    have hk := one_add_rpow_neg_one_sq_le ‖p.1 - p.2‖ (norm_nonneg _)
    have hρp : 0 ≤ ρ p.1 * ρ p.2 := mul_nonneg (hρ0 _) (hρ0 _)
    calc ρ p.1 * ρ p.2 * rpow1 p
        ≤ ρ p.1 * ρ p.2 * (4 * (1 + ‖p.1 - p.2‖ ^ (-(2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hk hρp
      _ = 4 * (ρ p.1 * ρ p.2 * rpow2 p) := by dsimp [rpow1, rpow2]; ring
  have hF_half_int : Integrable
      (fun p : Pos × Pos => ρ p.1 * ρ p.2 * rpow1 p) (volume.prod volume) := by
    refine Integrable.mono' (hF2_int.const_mul 4) hF1_meas
      (Filter.Eventually.of_forall fun p => ?_)
    have hρp : 0 ≤ ρ p.1 * ρ p.2 := mul_nonneg (hρ0 _) (hρ0 _)
    have hnn : 0 ≤ ρ p.1 * ρ p.2 * rpow1 p := by
      dsimp [rpow1]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hF1_le_F2 p
  refine ⟨4 * (1 + C2), by positivity, ?_, ?_⟩
  · exact hF_half_int
  · have hle : (∫ p : Pos × Pos, ρ p.1 * ρ p.2 * rpow1 p) ≤
        4 * ∫ p : Pos × Pos, ρ p.1 * ρ p.2 * rpow2 p := by
      rw [← integral_const_mul]
      refine integral_mono hF_half_int (hF2_int.const_mul 4) (fun p => hF1_le_F2 p)
    have hmain : (∫ p : Pos × Pos, ρ p.1 * ρ p.2 * rpow1 p) ≤ 4 * (1 + C2) :=
      hle.trans (by exact mul_le_mul_of_nonneg_left hF2_integral_le (by norm_num))
    calc (∫ p : Pos × Pos, spatialDensity f s p.1 * spatialDensity f s p.2 *
          (1 + ‖p.1 - p.2‖ ^ (-(1 : ℝ))) ^ 2)
        = ∫ p : Pos × Pos, ρ p.1 * ρ p.2 * rpow1 p := rfl
      _ ≤ 4 * (1 + C2) := hmain

/-- Integrability against `vlasovMeasure f t` is equivalent to integrability
against the Lebesgue density `f_t`. -/
lemma base_vlasov_integrable_iff {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔
      Integrable (fun z : Phase => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (base_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z : Phase => (ENNReal.ofReal (f t z)).toReal • g z) =
      fun z => f t z • g z := funext fun z => by
    rw [ENNReal.toReal_ofReal (h.positive t ht z).le]
  rw [e]

/-- For every spatial point `x`, the endpoint square weight times the spatial
marginal is integrable, with a uniform bound. -/
lemma spatialDensity_endpoint_fixed_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hprob : IsProbabilityMeasure (vlasovMeasure f s)) :
    (∀ x : Pos, Integrable (fun y : Pos =>
        spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2) volume) ∧
    (∀ x : Pos, ∫ y : Pos,
        spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2 ≤
          4 * (1 + (spatialDensityUniformBound h * (4 * Real.pi) + 1))) := by
  obtain ⟨C2, hC20, hC2eq, hconv_int, hconv_bound⟩ :=
    spatialDensity_rpow_neg_two_bound h hs hprob
  subst C2
  have hρ0 : ∀ y : Pos, 0 ≤ spatialDensity f s y := fun y =>
    integral_nonneg fun v => (h.positive s hs (y, v)).le
  have hρint : Integrable (spatialDensity f s) (volume : Measure Pos) := by
    obtain ⟨W, C, hC, hWint, hρbound, hρint⟩ := exists_spatialMajorant h
    exact hρint s hs
  refine ⟨?_, ?_⟩
  · intro x
    let g : Pos → ℝ := fun y =>
      spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2
    let maj : Pos → ℝ := fun y => 4 * (spatialDensity f s y +
      spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ)))
    have hmaj_int : Integrable maj volume := by
      have h1 : Integrable (fun y : Pos => 4 * spatialDensity f s y) volume :=
        hρint.const_mul 4
      have h2 : Integrable (fun y : Pos =>
          4 * (spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ)))) volume :=
        (hconv_int x).const_mul 4
      exact (h1.add h2).congr (Filter.Eventually.of_forall fun y => by
        simp only [maj, Pi.add_apply]; ring)
    have hg_meas : AEStronglyMeasurable g volume := by
      have hρc : Continuous (fun y : Pos => spatialDensity f s y) :=
        spatialDensity_continuous h hs
      have hn : Measurable (fun y : Pos => (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2) :=
        (measurable_const.add (((continuous_const.sub continuous_id).norm.measurable).pow_const _)).pow_const 2
      exact (hρc.measurable.mul hn).aestronglyMeasurable
    refine Integrable.mono' hmaj_int hg_meas (Filter.Eventually.of_forall fun y => ?_)
    have hρy0 : 0 ≤ spatialDensity f s y := hρ0 y
    have hpow1 : 0 ≤ ‖x - y‖ ^ (-(1 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    have hpow2 : 0 ≤ ‖x - y‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    have hnn : 0 ≤ g y := by
      dsimp [g]
      have hsq : 0 ≤ (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2 := sq_nonneg _
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hk := one_add_rpow_neg_one_sq_le ‖x - y‖ (norm_nonneg _)
    calc g y = spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2 := rfl
      _ ≤ spatialDensity f s y * (4 * (1 + ‖x - y‖ ^ (-(2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hk hρy0
      _ = maj y := by dsimp [maj]; ring
  · intro x
    have hEq : (fun y : Pos => spatialDensity f s y *
          (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2) =
        fun y : Pos => spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2 := rfl
    -- integrability again (avoid relying on previous branch)
    let g : Pos → ℝ := fun y =>
      spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2
    let maj : Pos → ℝ := fun y => 4 * (spatialDensity f s y +
      spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ)))
    have hmaj_int : Integrable maj volume := by
      have h1 : Integrable (fun y : Pos => 4 * spatialDensity f s y) volume :=
        hρint.const_mul 4
      have h2 : Integrable (fun y : Pos =>
          4 * (spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ)))) volume :=
        (hconv_int x).const_mul 4
      exact (h1.add h2).congr (Filter.Eventually.of_forall fun y => by
        simp only [maj, Pi.add_apply]; ring)
    have hg_meas : AEStronglyMeasurable g volume := by
      have hρc : Continuous (fun y : Pos => spatialDensity f s y) :=
        spatialDensity_continuous h hs
      have hn : Measurable (fun y : Pos => (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2) :=
        (measurable_const.add (((continuous_const.sub continuous_id).norm.measurable).pow_const _)).pow_const 2
      exact (hρc.measurable.mul hn).aestronglyMeasurable
    have hg_int : Integrable g volume := by
      refine Integrable.mono' hmaj_int hg_meas (Filter.Eventually.of_forall fun y => ?_)
      have hρy0 : 0 ≤ spatialDensity f s y := hρ0 y
      have hpow1 : 0 ≤ ‖x - y‖ ^ (-(1 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have hpow2 : 0 ≤ ‖x - y‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      have hnn : 0 ≤ g y := by
        dsimp [g]
        have hsq : 0 ≤ (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2 := sq_nonneg _
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hk := one_add_rpow_neg_one_sq_le ‖x - y‖ (norm_nonneg _)
      calc g y = spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2 := rfl
        _ ≤ spatialDensity f s y * (4 * (1 + ‖x - y‖ ^ (-(2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hk hρy0
        _ = maj y := by dsimp [maj]; ring
    have hle : (∫ y : Pos, g y) ≤ ∫ y : Pos, maj y :=
      integral_mono hg_int hmaj_int (fun y => by
        have hρy0 : 0 ≤ spatialDensity f s y := hρ0 y
        have hk := one_add_rpow_neg_one_sq_le ‖x - y‖ (norm_nonneg _)
        calc g y = spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2 := rfl
          _ ≤ spatialDensity f s y * (4 * (1 + ‖x - y‖ ^ (-(2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hk hρy0
          _ = maj y := by dsimp [maj]; ring)
    have hmaj_eq : (∫ y : Pos, maj y) =
        4 * ((∫ y : Pos, spatialDensity f s y) +
          (∫ y : Pos, spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ)))) := by
      have h1 : Integrable (fun y : Pos => spatialDensity f s y) volume := hρint
      have h2 : Integrable (fun y : Pos =>
          spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ))) volume := hconv_int x
      have hsplit : (fun y : Pos => maj y) =
          fun y : Pos => 4 * spatialDensity f s y +
            4 * (spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ))) := by
        funext y; dsimp [maj]; ring
      rw [hsplit, integral_add (h1.const_mul 4) (h2.const_mul 4)]
      rw [integral_const_mul, integral_const_mul]
      ring
    have hρmass : (∫ y : Pos, spatialDensity f s y) = 1 :=
      spatialDensity_integral_eq_one_of_prob h hs hprob
    have hboundx := hconv_bound x
    rw [hρmass] at hmaj_eq
    calc (∫ y : Pos, spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2)
        = ∫ y : Pos, g y := rfl
      _ ≤ ∫ y : Pos, maj y := hle
      _ = 4 * (1 + ∫ y : Pos, spatialDensity f s y * ‖x - y‖ ^ (-(2 : ℝ))) := by
          rw [hmaj_eq]
      _ ≤ 4 * (1 + (spatialDensityUniformBound h * (4 * Real.pi) + 1)) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)


/-- The physical endpoint majorant `C(1 + |x - x'|^{-1})` is a
Hilbert--Schmidt kernel against `vlasovMeasure f s`, with an explicit norm
bound in terms of the spatial-density singular bound. -/
lemma vlasovMeasure_physMajorant_memLp {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hprob : IsProbabilityMeasure (vlasovMeasure f s)) (C : ℝ) :
    IsHilbertSchmidtKernel (vlasovMeasure f s) (schatten4PhysMajorant C) ∧
      kernelHSNorm (vlasovMeasure f s) (schatten4PhysMajorant C) ≤
        |C| * Real.sqrt (4 * (1 + (spatialDensityUniformBound h * (4 * Real.pi) + 1))) := by
  let μ : Measure Phase := vlasovMeasure f s
  let hM : Phase → Phase → ℝ := schatten4PhysMajorant C
  let C2 : ℝ := spatialDensityUniformBound h * (4 * Real.pi) + 1
  obtain ⟨hfixed_int, hfixed_bound⟩ :=
    spatialDensity_endpoint_fixed_bound h hs hprob
  have hfixed_bound' : ∀ x : Pos, ∫ y : Pos,
      spatialDensity f s y * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2 ≤ 4 * (1 + C2) := by
    intro x; exact hfixed_bound x
  have hρ0 : ∀ y : Pos, 0 ≤ spatialDensity f s y := fun y =>
    integral_nonneg fun v => (h.positive s hs (y, v)).le
  let B : ℝ := C ^ 2 * (4 * (1 + C2))
  -- measurability of the squared kernel
  have hpos_meas : Measurable (fun p : Phase × Phase => ‖position p.1 - position p.2‖) := by
    have hcont : Continuous (fun z : Phase => position z) := continuous_fst
    exact ((hcont.comp continuous_fst).sub (hcont.comp continuous_snd)).norm.measurable
  have hbase_meas : Measurable (fun p : Phase × Phase =>
      C * (1 + ‖position p.1 - position p.2‖ ^ (-(1 : ℝ)))) := by
    have hpow : Measurable (fun p : Phase × Phase =>
        ‖position p.1 - position p.2‖ ^ (-(1 : ℝ))) := hpos_meas.pow_const _
    exact measurable_const.mul (measurable_const.add hpow)
  have hh_meas : AEStronglyMeasurable (Function.uncurry hM) (μ.prod μ) := by
    change AEStronglyMeasurable (fun p : Phase × Phase =>
      C * (1 + ‖position p.1 - position p.2‖ ^ (-(1 : ℝ)))) (μ.prod μ)
    exact hbase_meas.aestronglyMeasurable
  have hH_meas : AEStronglyMeasurable
      (fun p : Phase × Phase => (hM p.1 p.2) ^ 2) (μ.prod μ) := by
    change AEStronglyMeasurable (fun p : Phase × Phase =>
      (C * (1 + ‖position p.1 - position p.2‖ ^ (-(1 : ℝ)))) ^ 2) (μ.prod μ)
    exact (hbase_meas.pow_const 2).aestronglyMeasurable
  -- inner integrability and bound for every fixed first variable
  have hslice : ∀ z : Phase,
      Integrable (fun z' : Phase => (hM z z') ^ 2) μ ∧
        (∫ z' : Phase, (hM z z') ^ 2 ∂μ) ≤ B := by
    intro z
    let x : Pos := position z
    let wfun : Pos → ℝ := fun y => C ^ 2 * (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2
    have hwfun_meas : Measurable wfun := by
      have hn : Measurable (fun y : Pos => ‖x - y‖) :=
        ((continuous_const.sub continuous_id).norm).measurable
      have hpow : Measurable (fun y : Pos => (1 + ‖x - y‖ ^ (-(1 : ℝ))) ^ 2) :=
        (measurable_const.add (hn.pow_const _)).pow_const 2
      exact measurable_const.mul hpow
    -- integrability of the velocity-integrated function on phase volume
    have hphase_prod_int : Integrable
        (fun p : Pos × Pos => f s (p.1, p.2) * wfun p.1)
        ((volume : Measure Pos).prod (volume : Measure Pos)) := by
      have hF_meas : AEStronglyMeasurable
          (fun p : Pos × Pos => f s (p.1, p.2) * wfun p.1) (volume.prod volume) := by
        have hf_cont : Continuous (fun p : Pos × Pos => f s (p.1, p.2)) :=
          (h.contDiff_two s hs).continuous.comp continuous_id
        have h1 : Measurable (fun p : Pos × Pos => f s (p.1, p.2)) := hf_cont.measurable
        have h2 : Measurable (fun p : Pos × Pos => wfun p.1) :=
          hwfun_meas.comp measurable_fst
        exact (h1.mul h2).aestronglyMeasurable
      refine (integrable_prod_iff hF_meas).mpr ⟨?_, ?_⟩
      · refine Filter.Eventually.of_forall fun x' => ?_
        exact (h.classical.spatialDensity_integrable s hs x').mul_const (wfun x')
      · -- outer norm integral equals `ρ · wfun`
        have houter_meas : AEStronglyMeasurable
            (fun x' : Pos => ∫ v' : Pos, ‖f s (x', v') * wfun x'‖) volume := by
          have hm : AEStronglyMeasurable
              (fun p : Pos × Pos => ‖f s (p.1, p.2) * wfun p.1‖) (volume.prod volume) :=
            hF_meas.norm
          exact hm.integral_prod_right' (ν := volume)
        have hρw_int : Integrable (fun x' : Pos => spatialDensity f s x' * wfun x') volume := by
          have h1 := (hfixed_int x).const_mul (C ^ 2)
          refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
          dsimp [wfun]
          ring
        have hEq : (fun x' : Pos => ∫ v' : Pos, ‖f s (x', v') * wfun x'‖) =
            fun x' : Pos => spatialDensity f s x' * wfun x' := by
          funext x'
          have hnn : ∀ v' : Pos, 0 ≤ f s (x', v') * wfun x' := by
            intro v'
            have hfx : 0 ≤ f s (x', v') := (h.positive s hs (x', v')).le
            have hw : 0 ≤ wfun x' := by
              dsimp [wfun]
              have hsq : 0 ≤ (1 + ‖x - x'‖ ^ (-(1 : ℝ))) ^ 2 := sq_nonneg _
              positivity
            exact mul_nonneg hfx hw
          have hfun : (fun v' : Pos => ‖f s (x', v') * wfun x'‖) =
              fun v' : Pos => f s (x', v') * wfun x' := by
            funext v'
            rw [Real.norm_eq_abs, abs_of_nonneg (hnn v')]
          rw [hfun]
          have hrewrite : (fun v' : Pos => f s (x', v') * wfun x') =
              fun v' : Pos => wfun x' * f s (x', v') := by
            funext v'; ring
          rw [hrewrite, integral_const_mul]
          change wfun x' * (∫ a : Pos, f s (x', a)) =
            (∫ a : Pos, f s (x', a)) * wfun x'
          ring
        rw [hEq]
        exact hρw_int
    have hphase_int : Integrable
        (fun z' : Phase => f s z' * wfun (position z')) (volume : Measure Phase) := by
      rw [Measure.volume_eq_prod (Pos) (Pos)]
      -- `position z'` is `z'.1`
      simpa [position, sub_eq_add_neg] using hphase_prod_int
    have hg_int : Integrable (fun z' : Phase => wfun (position z')) μ := by
      refine (base_vlasov_integrable_iff h hs (g := fun z' : Phase => wfun (position z'))).mpr ?_
      simpa [smul_eq_mul] using hphase_int
    refine ⟨?_, ?_⟩
    · refine hg_int.congr (Filter.Eventually.of_forall fun z' => ?_)
      dsimp [hM, schatten4PhysMajorant, wfun]
      ring
    · have hEq : (fun z' : Phase => (hM z z') ^ 2) =
          fun z' : Phase => wfun (position z') := by
        funext z'
        dsimp [hM, schatten4PhysMajorant, wfun]
        ring
      rw [hEq]
      calc (∫ z' : Phase, wfun (position z') ∂μ)
          = ∫ z' : Phase, f s z' • wfun (position z') ∂(volume : Measure Phase) :=
            base_vlasov_integral h hs (fun z' : Phase => wfun (position z'))
        _ = ∫ x' : Pos, ∫ v' : Pos, f s (x', v') * wfun x' ∂volume ∂volume := by
            rw [Measure.volume_eq_prod (Pos) (Pos)]
            exact integral_prod (fun p : Pos × Pos => f s (p.1, p.2) * wfun p.1)
              hphase_prod_int
        _ = ∫ x' : Pos, spatialDensity f s x' * wfun x' ∂volume := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
            change (∫ v' : Pos, f s (x', v') * wfun x') =
              spatialDensity f s x' * wfun x'
            have hEq : (fun v' : Pos => f s (x', v') * wfun x') =
                fun v' : Pos => wfun x' * f s (x', v') := by
              funext v'; ring
            rw [hEq, integral_const_mul]
            change wfun x' * (∫ a : Pos, f s (x', a)) =
              (∫ a : Pos, f s (x', a)) * wfun x'
            ring
        _ = C ^ 2 * ∫ x' : Pos,
              spatialDensity f s x' * (1 + ‖x - x'‖ ^ (-(1 : ℝ))) ^ 2 ∂volume := by
            have hEq : (fun x' : Pos => spatialDensity f s x' * wfun x') =
                fun x' : Pos => C ^ 2 * (spatialDensity f s x' *
                  (1 + ‖x - x'‖ ^ (-(1 : ℝ))) ^ 2) := by
              funext x'; dsimp [wfun]; ring
            rw [hEq, integral_const_mul]
        _ ≤ C ^ 2 * (4 * (1 + C2)) := by
            refine mul_le_mul_of_nonneg_left (hfixed_bound' x) (sq_nonneg C)
        _ = B := by rfl
  -- outer integral of norms is integrable and bounded by B
  have houter_meas : AEStronglyMeasurable
      (fun z : Phase => ∫ z' : Phase, ‖(hM z z') ^ 2‖ ∂μ) μ := by
    have hH_norm : AEStronglyMeasurable
        (fun p : Phase × Phase => ‖(hM p.1 p.2) ^ 2‖) (μ.prod μ) :=
      hH_meas.norm
    exact hH_norm.integral_prod_right' (ν := μ)
  have houter_int : Integrable
      (fun z : Phase => ∫ z' : Phase, ‖(hM z z') ^ 2‖ ∂μ) μ := by
    refine Integrable.of_bound houter_meas B (Filter.Eventually.of_forall fun z => ?_)
    have hnn : ∀ z' : Phase, 0 ≤ (hM z z') ^ 2 := fun z' => sq_nonneg _
    have hint_nn : 0 ≤ ∫ z' : Phase, (hM z z') ^ 2 ∂μ :=
      integral_nonneg fun z' => sq_nonneg _
    have heq : (∫ z' : Phase, ‖(hM z z') ^ 2‖ ∂μ) =
        ∫ z' : Phase, (hM z z') ^ 2 ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      change ‖hM z z' ^ 2‖ = hM z z' ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq, Real.norm_eq_abs, abs_of_nonneg hint_nn]
    exact (hslice z).2
  -- integrability of the square of the majorant on `μ × μ`
  have houter_int' : Integrable
      (fun z : Phase => ∫ z' : Phase, (hM z z') ^ 2 ∂μ) μ := by
    refine houter_int.congr (Filter.Eventually.of_forall fun z => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    change ‖hM z z' ^ 2‖ = hM z z' ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have houter_int_curried : Integrable
      (fun x : Phase => ∫ y : Phase, ‖hM x y ^ 2‖ ∂μ) μ := by
    simpa [Function.uncurry] using houter_int
  have hH_int : Integrable (fun p : Phase × Phase => (hM p.1 p.2) ^ 2) (μ.prod μ) :=
    (integrable_prod_iff hH_meas).mpr
      ⟨Filter.Eventually.of_forall fun z => (hslice z).1, houter_int_curried⟩
  have hh_hs : IsHilbertSchmidtKernel (vlasovMeasure f s) (schatten4PhysMajorant C) := by
    rw [IsHilbertSchmidtKernel]
    refine (memLp_two_iff_integrable_sq hh_meas).2 ?_
    simpa [Function.uncurry, hM] using hH_int
  refine ⟨hh_hs, ?_⟩
  -- kernel norm bound
  have hnormZ : kernelHSNormSq μ hM = ∫ p : Phase × Phase, (hM p.1 p.2) ^ 2 ∂(μ.prod μ) := rfl
  have hnormEq : kernelHSNormSq μ hM =
      ∫ z : Phase, ∫ z' : Phase, (hM z z') ^ 2 ∂μ ∂μ := by
    rw [hnormZ]
    have hint := hH_int
    rw [integral_prod (fun p : Phase × Phase => (hM p.1 p.2) ^ 2) hint]
  have hinner_int : Integrable (fun z : Phase => ∫ z' : Phase, (hM z z') ^ 2 ∂μ) μ := by
    have hm := hH_meas.integral_prod_right' (ν := μ)
    refine Integrable.mono' (integrable_const B) hm (Filter.Eventually.of_forall fun z => ?_)
    have hint_nn : 0 ≤ ∫ z' : Phase, (hM z z') ^ 2 ∂μ :=
      integral_nonneg fun z' => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hint_nn]
    exact (hslice z).2
  have hB_integral : (∫ z : Phase, (fun _ => B) z ∂μ) = B := by
    rw [integral_const, Measure.real, measure_univ]
    simp
  have hsq_le : kernelHSNormSq μ hM ≤ B := by
    rw [hnormEq]
    calc (∫ z : Phase, ∫ z' : Phase, (hM z z') ^ 2 ∂μ ∂μ)
        ≤ ∫ z : Phase, B ∂μ :=
          integral_mono hinner_int (integrable_const B)
            (fun z => (hslice z).2)
      _ = B := hB_integral
  calc kernelHSNorm μ hM = Real.sqrt (kernelHSNormSq μ hM) := rfl
    _ ≤ Real.sqrt B := Real.sqrt_le_sqrt hsq_le
    _ = |C| * Real.sqrt (4 * (1 + C2)) := by
        dsimp [B]
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs]


/-- Pulling back the physical endpoint majorant to the initial frame preserves
its kernel Hilbert--Schmidt norm (by measure transport). -/
lemma kernelHSNorm_endpointMajorant_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (C : ℝ) :
    kernelHSNorm (vlasovMeasure f 0) (schatten4EndpointMajorant Φ s C) =
      kernelHSNorm (vlasovMeasure f s) (schatten4PhysMajorant C) := by
  have hmp : MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s) :=
    hframe.pushes_measure s hs
  have emb : MeasurableEmbedding (Φ s 0) :=
    pl_forwardCharacteristic_measurableEmbedding hframe hs
  have hmp2 : MeasurePreserving (Prod.map (Φ s 0) (Φ s 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    hmp.prod hmp
  have emb2 : MeasurableEmbedding (Prod.map (Φ s 0) (Φ s 0)) :=
    MeasurableEmbedding.prodMap emb emb
  have hsq : kernelHSNormSq (vlasovMeasure f 0) (schatten4EndpointMajorant Φ s C) =
      kernelHSNormSq (vlasovMeasure f s) (schatten4PhysMajorant C) := by
    unfold kernelHSNormSq
    have hcomp := hmp2.integral_comp emb2
      (fun p : Phase × Phase => (schatten4PhysMajorant C p.1 p.2) ^ 2)
    simpa [schatten4EndpointMajorant, Function.comp_def, Prod.map] using hcomp
  rw [kernelHSNorm, kernelHSNorm, hsq]

/-- **Uniform `hT4` from the physical composition bound alone.**  The
Hilbert--Schmidt property and norm bound of the endpoint majorant are
automatic from `BaseProfile`; the only remaining analytic input is the
physical composition inequality against `vlasovMeasure f s`. -/
theorem hT4_of_physCompOnly {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) (D : LinearisedPropagatorData α T f)
    {C : ℝ} (hC : 0 ≤ C)
    (hphys_comp : ∀ s (hs : s ∈ profileTimeInterval T),
      ∀ᵐ p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)),
        ∫⁻ w, ‖linearisedKernel α f s w p.1 * linearisedKernel α f s w p.2‖ₑ
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (schatten4PhysMajorant C p.1 p.2)) :
    ∃ hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s),
      ∀ s (hs : s ∈ profileTimeInterval T),
        schatten4Norm (D.Tfam s) (hT4 s hs) ≤
          Real.sqrt (|C| * Real.sqrt
            (4 * (1 + (spatialDensityUniformBound hbase * (4 * Real.pi) + 1)))) := by
  have hprob : ∀ s (hs : s ∈ profileTimeInterval T),
      IsProbabilityMeasure (vlasovMeasure f s) := fun s hs =>
    hbase.isProbabilityMeasure_vlasovMeasure D.frame hs
  refine hT4_of_physCompBound hbase D hC
    (K := |C| * Real.sqrt
      (4 * (1 + (spatialDensityUniformBound hbase * (4 * Real.pi) + 1))))
    (fun s hs => (vlasovMeasure_physMajorant_memLp hbase hs (hprob s hs) C).1)
    hphys_comp ?_
  intro s hs
  rw [kernelHSNorm_endpointMajorant_eq D.frame hs C]
  exact (vlasovMeasure_physMajorant_memLp hbase hs (hprob s hs) C).2

end RieszChaos.ProofsB
