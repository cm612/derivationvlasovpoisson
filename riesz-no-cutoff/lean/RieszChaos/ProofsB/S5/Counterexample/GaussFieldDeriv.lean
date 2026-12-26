module

public import RieszChaos.ProofsB.S5.Counterexample.GaussFieldRemainder

/-!
# Differentiability of the Gaussian Riesz field

Combining the near and far estimates gives a global `o(|w|)` remainder for
`gaussField α`, hence its Fréchet derivative is `gaussFieldDeriv α`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal

namespace S5Counterexample

open RieszChaos RieszChaos.ProofsB RieszChaos.Geometry

/-- Remainder bound `O(|w|^{3-α})` for the Gaussian Riesz field. -/
lemma exists_gaussField_remainder_bound {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x0 w : Pos), ‖w‖ ≤ 1 / 3 →
      ‖gaussField α (x0 + w) - gaussField α x0 - gaussFieldDeriv α x0 w‖ ≤
        C * ‖w‖ ^ (3 - α) := by
  obtain ⟨Cn, hCn0, hCn⟩ := exists_gaussField_remainder_near_bound hα1 hα2
  obtain ⟨Cf, hCf0, hCf⟩ := exists_gaussField_remainder_far_bound hα1 hα2
  refine ⟨Cn + Cf, by linarith, fun x0 w hw => ?_⟩
  by_cases hw0 : ‖w‖ = 0
  · have hwz : w = 0 := norm_eq_zero.mp hw0
    subst hwz
    have hrpow : (0 : ℝ) ^ (3 - α) = 0 := Real.zero_rpow (by linarith : 3 - α ≠ 0)
    have hzero : gaussFieldDeriv α x0 (0 : Pos) = 0 := by
      unfold gaussFieldDeriv
      rw [ContinuousLinearMap.integral_apply
        (gaussFieldDeriv_integrand_integrable hα1 hα2 x0) 0]
      simp
    simp [hzero, hrpow]
  · have hrpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have hRiesz : IsRieszExponent α := ⟨hα1, by linarith⟩
    set r := ‖w‖
    let Aint : Pos → Pos := fun y => gaussPos y • rieszKernel α (x0 + w - y)
    let Bint : Pos → Pos := fun y => gaussPos y • rieszKernel α (x0 - y)
    let Lint : Pos → Pos →L[ℝ] Pos := fun y => gaussPos y • DKsmooth α (x0 - y)
    let Cint : Pos → Pos := fun y => gaussPos y • (DKsmooth α (x0 - y) w)
    let R : Pos → Pos := fun y =>
      rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) - DKsmooth α (x0 - y) w
    have hAi : Integrable Aint volume := gaussField_integrand_integrable hRiesz (x0 + w)
    have hBi : Integrable Bint volume := gaussField_integrand_integrable hRiesz x0
    have hLi : Integrable Lint volume := gaussFieldDeriv_integrand_integrable hα1 hα2 x0
    have hCi : Integrable Cint volume := by
      refine (hLi.apply_continuousLinearMap w).congr (Filter.Eventually.of_forall fun y => ?_)
      rfl
    have hAB : Integrable (fun y : Pos => Aint y - Bint y) volume := hAi.sub hBi
    have hRint : Integrable (fun y : Pos => gaussPos y • R y) volume := by
      refine (hAB.sub hCi).congr (Filter.Eventually.of_forall fun y => ?_)
      change Aint y - Bint y - Cint y = gaussPos y • R y
      simp only [Aint, Bint, Cint, R]
      rw [smul_sub, smul_sub]
    have hD : gaussFieldDeriv α x0 w =
        ∫ y : Pos, Cint y := by
      unfold gaussFieldDeriv
      rw [ContinuousLinearMap.integral_apply hLi w]
      apply integral_congr_ae
      filter_upwards with y
      simp only [Cint, Lint]
      rfl
    have hId : gaussField α (x0 + w) - gaussField α x0 - gaussFieldDeriv α x0 w =
        ∫ y : Pos, gaussPos y • R y := by
      rw [hD]
      unfold gaussField
      rw [← integral_sub hAi hBi, ← integral_sub hAB hCi]
      apply integral_congr_ae
      filter_upwards with y
      simp only [R]
      rw [smul_sub, smul_sub]
    have hfnorm : Integrable (fun y : Pos => gaussPos y * ‖R y‖) volume := by
      have h := integrable_gaussField_remainder hα1 hα2 x0 w
      refine h.congr (Filter.Eventually.of_forall fun y => ?_)
      rfl
    have hAmeas : MeasurableSet (Metric.ball x0 (3 * r)) := measurableSet_ball
    have hsplit : (∫ y : Pos, gaussPos y * ‖R y‖ ∂(volume : Measure Pos)) =
        (∫ y in Metric.ball x0 (3 * r), gaussPos y * ‖R y‖ ∂(volume : Measure Pos)) +
          (∫ y in (Metric.ball x0 (3 * r))ᶜ,
            gaussPos y * ‖R y‖ ∂(volume : Measure Pos)) :=
      (integral_add_compl (μ := volume) (s := Metric.ball x0 (3 * r))
        (f := fun y : Pos => gaussPos y * ‖R y‖) hAmeas hfnorm).symm
    have hnear := hCn x0 w hrpos hw
    have hfar := hCf x0 w hrpos hw
    have hrpow_nonneg : 0 ≤ r ^ (3 - α) := Real.rpow_nonneg (norm_nonneg w) _
    calc ‖gaussField α (x0 + w) - gaussField α x0 - gaussFieldDeriv α x0 w‖
        = ‖∫ y : Pos, gaussPos y • R y ∂(volume : Measure Pos)‖ := by rw [hId]
      _ ≤ ∫ y : Pos, ‖gaussPos y • R y‖ ∂(volume : Measure Pos) :=
          norm_integral_le_integral_norm _
      _ = ∫ y : Pos, gaussPos y * ‖R y‖ ∂(volume : Measure Pos) := by
          apply integral_congr_ae
          filter_upwards with y
          rw [norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]
      _ = (∫ y in Metric.ball x0 (3 * r), gaussPos y * ‖R y‖ ∂(volume : Measure Pos)) +
            (∫ y in (Metric.ball x0 (3 * r))ᶜ,
              gaussPos y * ‖R y‖ ∂(volume : Measure Pos)) := hsplit
      _ ≤ Cn * r ^ (3 - α) + Cf * r ^ (3 - α) := by
          apply add_le_add
          · simpa [R, r] using hnear
          · simpa [R, r] using hfar
      _ = (Cn + Cf) * ‖w‖ ^ (3 - α) := by ring


/-- The Gaussian Riesz field is differentiable everywhere with derivative
`gaussFieldDeriv`. -/
theorem gaussField_hasFDerivAt {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (x0 : Pos) :
    HasFDerivAt (gaussField α) (gaussFieldDeriv α x0) x0 := by
  obtain ⟨C, hC0, hC⟩ := exists_gaussField_remainder_bound hα1 hα2
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hpow_cont : Continuous (fun w : Pos => C * ‖w‖ ^ (2 - α)) := by
    have hexp : 0 ≤ 2 - α := by linarith
    exact continuous_const.mul (Real.continuous_rpow_const hexp |>.comp continuous_norm)
  have hpow_zero : C * (0 : ℝ) ^ (2 - α) = 0 := by
    rw [Real.zero_rpow (by linarith : 2 - α ≠ 0), mul_zero]
  have hpow_tend : Tendsto (fun w : Pos => C * ‖w‖ ^ (2 - α)) (𝓝 0) (𝓝 0) := by
    have := hpow_cont.tendsto 0
    simpa [hpow_zero] using this
  filter_upwards [hpow_tend.eventually (Iio_mem_nhds hc),
    Metric.ball_mem_nhds (0 : Pos) (by norm_num : (0 : ℝ) < 1 / 3)] with w hwsmall hwball
  have hw_le : ‖w‖ ≤ 1 / 3 := by
    have := hwball
    rw [Metric.mem_ball, dist_zero_right] at this
    exact le_of_lt this
  have hbound := hC x0 w hw_le
  have hpow_split : ‖w‖ ^ (3 - α) = ‖w‖ ^ (2 - α) * ‖w‖ := by
    by_cases h0 : ‖w‖ = 0
    · have h3 : 3 - α ≠ 0 := by linarith
      have h2 : 2 - α ≠ 0 := by linarith
      simp [h0, Real.zero_rpow h3, Real.zero_rpow h2]
    · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
      calc ‖w‖ ^ (3 - α) = ‖w‖ ^ (2 - α + 1) := by congr 1; ring
        _ = ‖w‖ ^ (2 - α) * ‖w‖ ^ (1 : ℝ) := Real.rpow_add hpos _ _
        _ = ‖w‖ ^ (2 - α) * ‖w‖ := by rw [Real.rpow_one]
  calc ‖gaussField α (x0 + w) - gaussField α x0 - gaussFieldDeriv α x0 w‖
      ≤ C * ‖w‖ ^ (3 - α) := hbound
    _ = (C * ‖w‖ ^ (2 - α)) * ‖w‖ := by rw [hpow_split]; ring
    _ ≤ c * ‖w‖ := by
        exact mul_le_mul_of_nonneg_right (le_of_lt hwsmall) (norm_nonneg w)


/-- The trace of `DKsmooth` at every point. -/
lemma trace_DKsmooth (α : ℝ) (hα : 1 < α) (z : Pos) :
    (∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (DKsmooth α z (EuclideanSpace.single i (1 : ℝ)))) =
      (2 - α) * ‖z‖ ^ (-(1 + α)) := by
  by_cases hz : z = 0
  · subst hz
    have hzpn : (0 : ℝ) ^ (-α + -1) = 0 := Real.zero_rpow (by linarith)
    simp [DKsmooth, hzpn]
  · rw [DKsmooth_of_ne_zero hz]
    exact trace_fderiv_rieszKernel hz

/-- The derivative of the Gaussian Riesz field at the origin is nonzero. -/
lemma gaussFieldDeriv_zero_ne (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    gaussFieldDeriv α 0 ≠ 0 := by
  intro hL0
  let e : Fin 3 → Pos := fun i => EuclideanSpace.single i (1 : ℝ)
  let T : Fin 3 → ((Pos →L[ℝ] Pos) →L[ℝ] ℝ) := fun i =>
    (innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ Pos (e i))
  let traceCLM : (Pos →L[ℝ] Pos) →L[ℝ] ℝ := ∑ i, T i
  have htrace_apply : ∀ L : Pos →L[ℝ] Pos,
      traceCLM L = ∑ i : Fin 3, inner ℝ (e i) (L (e i)) := by
    intro L
    simp [traceCLM, T, Finset.sum_apply]
  have hLint : Integrable (fun y : Pos => gaussPos y • DKsmooth α (0 - y))
      (volume : Measure Pos) :=
    gaussFieldDeriv_integrand_integrable hα1 hα2 0
  have htrace : traceCLM (gaussFieldDeriv α 0) =
      ∫ y : Pos, gaussPos y * ((2 - α) * ‖y‖ ^ (-(1 + α))) ∂(volume : Measure Pos) := by
    unfold gaussFieldDeriv
    rw [← ContinuousLinearMap.integral_comp_comm traceCLM hLint]
    apply integral_congr_ae
    filter_upwards with y
    have hzero : (0 : Pos) - y = -y := zero_sub y
    have hlin : traceCLM (gaussPos y • DKsmooth α (0 - y)) =
        gaussPos y * traceCLM (DKsmooth α (0 - y)) := by
      rw [htrace_apply, htrace_apply]
      change (∑ i : Fin 3, inner ℝ (e i) (gaussPos y • (DKsmooth α (0 - y) (e i)))) =
        gaussPos y * ∑ i : Fin 3, inner ℝ (e i) (DKsmooth α (0 - y) (e i))
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right]
    rw [hlin, htrace_apply, hzero]
    rw [trace_DKsmooth α hα1 (-y), norm_neg]
  -- positivity of J
  let Jfun : Pos → ℝ := fun y => gaussPos y * ‖y‖ ^ (-(1 + α))
  have hJint : Integrable Jfun volume := by
    have h := integrable_gaussPos_mul_rpow_sub
      (q := 1 + α) (by linarith) (by linarith) (0 : Pos)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [Jfun]
    rw [zero_sub, norm_neg]
  have hJnonneg : 0 ≤ᵐ[volume] Jfun :=
    Filter.Eventually.of_forall fun y =>
      mul_nonneg (gaussPos_nonneg y) (Real.rpow_nonneg (norm_nonneg _) _)
  have hJpos : 0 < ∫ y : Pos, Jfun y ∂(volume : Measure Pos) := by
    let y0 : Pos := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hy0_norm : ‖y0‖ = 1 / 2 := by
      simp [y0]
    have hy0_ne : y0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hy0_norm
      norm_num at hy0_norm
    have hcont : ContinuousAt Jfun y0 := by
      have h1 : ContinuousAt (fun y : Pos => gaussPos y) y0 :=
        gaussPos_continuous.continuousAt
      have h2 : ContinuousAt (fun y : Pos => ‖y‖ ^ (-(1 + α))) y0 :=
        continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy0_ne))
      exact h1.mul h2
    have hJ0pos : 0 < Jfun y0 := by
      dsimp [Jfun]
      exact mul_pos (gaussPos_pos y0)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0_ne) _)
    have hnhds : {y : Pos | Jfun y ≠ 0} ∈ 𝓝 y0 :=
      hcont.eventually_ne hJ0pos.ne'
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ε, hε, hball⟩ := hnhds
    have hsub : Metric.ball y0 ε ⊆ Function.support Jfun := by
      intro y hy
      exact hball hy
    have hmeas_pos : 0 < volume (Function.support Jfun) :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume y0 hε) (measure_mono hsub)
    exact (integral_pos_iff_support_of_nonneg_ae hJnonneg hJint).2 hmeas_pos
  have hRhs_pos : 0 < (2 - α) * ∫ y : Pos, Jfun y ∂(volume : Measure Pos) :=
    mul_pos (by linarith) hJpos
  have hRhs_eq : (∫ y : Pos, gaussPos y * ((2 - α) * ‖y‖ ^ (-(1 + α)))
      ∂(volume : Measure Pos)) =
      (2 - α) * ∫ y : Pos, Jfun y ∂(volume : Measure Pos) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [Jfun]
    ring
  have hzero : traceCLM (gaussFieldDeriv α 0) = 0 := by
    rw [hL0]
    simp [traceCLM]
  rw [htrace, hRhs_eq] at hzero
  linarith

end S5Counterexample
