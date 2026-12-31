module

public import VPFPChaos.Tracking.A2.L2Density
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# A2: extension of the uniform `L²` second Riesz bound to measurable `L²` fields

We combine the smooth compactly supported bound with the density of smooth compactly
supported fields in `L²` and Fatou's lemma.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- `trkA2_DKQ φ a Q y` is the integral against the `L²` kernel `trkA2_DKernelCLM`. -/
lemma trkA2_DKQ_eq_integral_CLM (φ : Pos → ℝ) {a : ℝ} (ha : 0 < a) {Q : Pos → Pos}
    (hφ : trkA2_Mollifier φ) (y : Pos) :
    trkA2_DKQ φ a Q y =
      ∫ z : Pos, trkA2_DKernelCLM φ a (y - z) (Q z) := by
  unfold trkA2_DKQ trkA2_DKernelCLM
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact trkA2_DKernel_eq_fderiv hφ ha (y - z) (Q z)

/-- Integrability of the `L²` kernel integrand for a measurable square-integrable field. -/
lemma trkA2_DKQ_integrand_integrable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos)) (y : Pos) :
    Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - z) (Q z))
      (volume : Measure Pos) := by
  let k : Pos → (Pos →L[ℝ] Pos) := trkA2_DKernelCLM φ a
  have hk_cont : Continuous k := trkA2_DKernelCLM_continuous hφ ha
  have hf_cont : Continuous (fun z : Pos => ‖k (y - z)‖) :=
    (hk_cont.comp (continuous_const.sub continuous_id)).norm
  have hf2 : Integrable (fun z : Pos => ‖k (y - z)‖ ^ 2) := by
    have hk2 : Integrable (fun x : Pos => ‖k x‖ ^ 2) := by
      simpa [k] using trkA2_DKernelCLM_integrable_sq hφ ha
    exact hk2.comp_sub_left y
  have hg_meas : AEStronglyMeasurable (fun z : Pos => ‖Q z‖) (volume : Measure Pos) :=
    hQm.norm.aestronglyMeasurable
  have hprod_int : Integrable (fun z : Pos => ‖k (y - z)‖ * ‖Q z‖) :=
    trkA2_integrable_mul_of_sq hf_cont.aestronglyMeasurable hg_meas hf2 hQ2
  let zin : Pos → Pos := fun z : Pos => k (y - z) (Q z)
  have hzin_meas : Measurable zin := by
    refine trkA2_measurable_pos (fun j => ?_)
    have hEq : (fun z : Pos => (zin z).ofLp j) = fun z : Pos =>
        ∑ i : Fin 3, Q z i * (k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j := by
      funext z
      exact trkA2_clm_apply_coord (k (y - z)) (Q z) j
    rw [hEq]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hQi : Measurable (fun z : Pos => Q z i) :=
      ((trkA2_coord i).continuous.measurable).comp hQm
    have hKcont : Continuous (fun z : Pos =>
        (k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j) := by
      have hclm : Continuous (fun z : Pos => k (y - z)) :=
        hk_cont.comp (continuous_const.sub continuous_id)
      have happ : Continuous (fun z : Pos =>
          k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
        hclm.clm_apply continuous_const
      exact ((trkA2_coord j).continuous).comp happ
    exact hQi.mul hKcont.measurable
  refine hprod_int.mono' hzin_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hle : ‖zin z‖ ≤ ‖k (y - z)‖ * ‖Q z‖ :=
    (k (y - z)).le_opNorm (Q z)
  simpa [Real.norm_eq_abs] using hle

/-- `trkA2_lp 2` agrees with Mathlib's `eLpNorm` at exponent `2`. -/
lemma trkA2_lp_eq_eLpNorm_two {F : Pos → Pos}
    (hFm : AEStronglyMeasurable F (volume : Measure Pos)) :
    trkA2_lp 2 F = eLpNorm F 2 (volume : Measure Pos) := by
  unfold trkA2_lp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hFm]
  have hto : (2 : ENNReal).toReal = 2 := by norm_num
  rw [hto]
  have hfun : (fun y : Pos => ENNReal.ofReal (‖F y‖ ^ (2 : ℝ))) =
      fun y : Pos => ‖F y‖ₑ ^ (2 : ℝ) := by
    funext y
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)).symm
  rw [hfun]

/-- Squaring `trkA2_lp 2` gives the defining `lintegral`. -/
lemma trkA2_lp_two_sq_eq_lintegral {F : Pos → Pos} :
    (trkA2_lp 2 F) ^ 2 = ∫⁻ y : Pos, ENNReal.ofReal (‖F y‖ ^ (2 : ℝ)) := by
  unfold trkA2_lp
  rw [← ENNReal.rpow_natCast]
  rw [← ENNReal.rpow_mul]
  norm_num

/-- `trkA2_lp 2` is finite for a square-integrable measurable field. -/
lemma trkA2_lp_two_ne_top_of_integrable {F : Pos → Pos}
    (hFm : AEStronglyMeasurable F (volume : Measure Pos))
    (hF2 : Integrable (fun y : Pos => ‖F y‖ ^ 2) (volume : Measure Pos)) :
    trkA2_lp 2 F ≠ ⊤ := by
  have hint : Integrable (fun y : Pos => ‖F y‖ ^ (2 : ℝ)) (volume : Measure Pos) := by
    simpa [Real.rpow_two] using hF2
  have hnorm := trkA2_lp_two_eq_ofReal_sqrt hint
  rw [hnorm]
  exact ENNReal.ofReal_ne_top

/-- Linearity of `trkA2_DKQ φ a` for square-integrable measurable fields. -/
lemma trkA2_DKQ_sub_eq {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q1 Q2 : Pos → Pos} (hQ1m : Measurable Q1) (hQ2m : Measurable Q2)
    (hQ1sq : Integrable (fun z : Pos => ‖Q1 z‖ ^ 2) (volume : Measure Pos))
    (hQ2sq : Integrable (fun z : Pos => ‖Q2 z‖ ^ 2) (volume : Measure Pos)) (y : Pos) :
    trkA2_DKQ φ a Q1 y - trkA2_DKQ φ a Q2 y =
      trkA2_DKQ φ a (fun z : Pos => Q1 z - Q2 z) y := by
  let k : Pos → (Pos →L[ℝ] Pos) := trkA2_DKernelCLM φ a
  have hint1 : Integrable (fun z : Pos => k (y - z) (Q1 z)) (volume : Measure Pos) :=
    trkA2_DKQ_integrand_integrable hφ ha hQ1m hQ1sq y
  have hint2 : Integrable (fun z : Pos => k (y - z) (Q2 z)) (volume : Measure Pos) :=
    trkA2_DKQ_integrand_integrable hφ ha hQ2m hQ2sq y
  have hrepr1 : trkA2_DKQ φ a Q1 y = ∫ z : Pos, k (y - z) (Q1 z) :=
    trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q1) y
  have hrepr2 : trkA2_DKQ φ a Q2 y = ∫ z : Pos, k (y - z) (Q2 z) :=
    trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q2) y
  have hreprD : trkA2_DKQ φ a (fun z : Pos => Q1 z - Q2 z) y =
      ∫ z : Pos, k (y - z) (Q1 z - Q2 z) :=
    trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := fun z : Pos => Q1 z - Q2 z) y
  calc trkA2_DKQ φ a Q1 y - trkA2_DKQ φ a Q2 y
      = (∫ z : Pos, k (y - z) (Q1 z)) - ∫ z : Pos, k (y - z) (Q2 z) := by
          rw [hrepr1, hrepr2]
    _ = ∫ z : Pos, (k (y - z) (Q1 z) - k (y - z) (Q2 z)) :=
          (integral_sub hint1 hint2).symm
    _ = ∫ z : Pos, k (y - z) (Q1 z - Q2 z) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [map_sub]
    _ = trkA2_DKQ φ a (fun z : Pos => Q1 z - Q2 z) y := hreprD.symm

/-- Pointwise bound for the difference of two `L²` fields. -/
lemma trkA2_DKQ_diff_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q1 Q2 : Pos → Pos} (hQ1m : Measurable Q1) (hQ2m : Measurable Q2)
    (hQ1sq : Integrable (fun z : Pos => ‖Q1 z‖ ^ 2) (volume : Measure Pos))
    (hQ2sq : Integrable (fun z : Pos => ‖Q2 z‖ ^ 2) (volume : Measure Pos))
    (hdiffsq : Integrable (fun z : Pos => ‖Q1 z - Q2 z‖ ^ 2) (volume : Measure Pos))
    (y : Pos) :
    ‖trkA2_DKQ φ a Q1 y - trkA2_DKQ φ a Q2 y‖ ≤
      Real.sqrt (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ 2) *
        Real.sqrt (∫ z : Pos, ‖Q1 z - Q2 z‖ ^ 2) := by
  have hsub := trkA2_DKQ_sub_eq hφ ha hQ1m hQ2m hQ1sq hQ2sq y
  rw [hsub]
  have hdiff_meas : Measurable (fun z : Pos => Q1 z - Q2 z) := hQ1m.sub hQ2m
  have h' : Integrable (fun z : Pos => ‖(fun z : Pos => Q1 z - Q2 z) z‖ ^ 2)
      (volume : Measure Pos) := by simpa using hdiffsq
  exact trkA2_DKQ_pointwise_bound hφ ha hdiff_meas h' y

/-- `eLpNorm` at exponent `2` in terms of the real squared `L²` integral. -/
lemma trkA2_eLpNorm_two_eq_ofReal_sqrt {F : Pos → Pos}
    (hFm : AEStronglyMeasurable F (volume : Measure Pos))
    (hF2 : Integrable (fun y : Pos => ‖F y‖ ^ 2) (volume : Measure Pos)) :
    eLpNorm F 2 (volume : Measure Pos) =
      ENNReal.ofReal (Real.sqrt (∫ y : Pos, ‖F y‖ ^ 2)) := by
  have hint : Integrable (fun y : Pos => ‖F y‖ ^ (2 : ℝ)) (volume : Measure Pos) := by
    simpa [Real.rpow_two] using hF2
  rw [← trkA2_lp_eq_eLpNorm_two hFm]
  have h := trkA2_lp_two_eq_ofReal_sqrt hint
  have hint_eq : (∫ y : Pos, ‖F y‖ ^ (2 : ℝ)) = ∫ y : Pos, ‖F y‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.rpow_two]
  rwa [hint_eq] at h

/-- If `Q - hₙ → 0` in `L²` (squared integral), then `‖hₙ‖_{L²} → ‖Q‖_{L²}`. -/
lemma trkA2_eLpNorm_tend_of_diff_sq_tend {Q : Pos → Pos} {hn : ℕ → Pos → Pos}
    (hQm : Measurable Q) (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos))
    (hhn_meas : ∀ n : ℕ, Measurable (hn n))
    (hhn2 : ∀ n : ℕ, Integrable (fun z : Pos => ‖hn n z‖ ^ 2) (volume : Measure Pos))
    (hQhn_int : ∀ n : ℕ,
      Integrable (fun z : Pos => ‖Q z - hn n z‖ ^ 2) (volume : Measure Pos))
    (hDtend : Tendsto (fun n : ℕ => ∫ z : Pos, ‖Q z - hn n z‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => eLpNorm (hn n) 2 (volume : Measure Pos)) atTop
      (𝓝 (eLpNorm Q 2 (volume : Measure Pos))) := by
  have hQmem : MemLp Q 2 (volume : Measure Pos) := by
    rw [memLp_two_iff_integrable_sq_norm hQm.aestronglyMeasurable]
    exact hQ2
  have hhnmem : ∀ n : ℕ, MemLp (hn n) 2 (volume : Measure Pos) := by
    intro n
    rw [memLp_two_iff_integrable_sq_norm (hhn_meas n).aestronglyMeasurable]
    exact hhn2 n
  have hQne : eLpNorm Q 2 (volume : Measure Pos) ≠ ⊤ := hQmem.eLpNorm_ne_top
  have hhnne : ∀ n : ℕ, eLpNorm (hn n) 2 (volume : Measure Pos) ≠ ⊤ :=
    fun n => (hhnmem n).eLpNorm_ne_top
  have hδne : ∀ n : ℕ,
      eLpNorm (Q - hn n) 2 (volume : Measure Pos) ≠ ⊤ :=
    fun n => (hQmem.sub (hhnmem n)).eLpNorm_ne_top
  have hδtend : Tendsto (fun n : ℕ =>
      eLpNorm (Q - hn n) 2 (volume : Measure Pos)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (∫ z : Pos, ‖Q z - hn n z‖ ^ 2))
        atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hDtend
      simpa [Function.comp_def, Real.sqrt_zero] using h
    have hof : Tendsto (fun n : ℕ => ENNReal.ofReal
        (Real.sqrt (∫ z : Pos, ‖Q z - hn n z‖ ^ 2))) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal hsqrt
      simpa using h
    refine hof.congr' ?_
    filter_upwards with n
    have hmeas : AEStronglyMeasurable (Q - hn n) (volume : Measure Pos) :=
      hQm.aestronglyMeasurable.sub (hhn_meas n).aestronglyMeasurable
    exact (trkA2_eLpNorm_two_eq_ofReal_sqrt hmeas (hQhn_int n)).symm
  have hupper : ∀ n : ℕ, eLpNorm (hn n) 2 (volume : Measure Pos) ≤
      eLpNorm Q 2 (volume : Measure Pos) +
        eLpNorm (Q - hn n) 2 (volume : Measure Pos) := by
    intro n
    have h := eLpNorm_add_le (μ := (volume : Measure Pos)) (p := 2)
      (f := hn n - Q) (g := Q) (by norm_num)
    have heq : (hn n - Q) + Q = hn n := by
      funext z
      simp
    rw [heq, eLpNorm_sub_comm (hn n) Q 2 (volume : Measure Pos)] at h
    simpa [add_comm] using h
  have hlower : ∀ n : ℕ, eLpNorm Q 2 (volume : Measure Pos) ≤
      eLpNorm (Q - hn n) 2 (volume : Measure Pos) +
        eLpNorm (hn n) 2 (volume : Measure Pos) := by
    intro n
    have h := eLpNorm_add_le (μ := (volume : Measure Pos)) (p := 2)
      (f := Q - hn n) (g := hn n) (by norm_num)
    have heq : (Q - hn n) + hn n = Q := by
      funext z
      simp
    rwa [heq] at h
  have hδreal_tend : Tendsto (fun n : ℕ =>
      (eLpNorm (Q - hn n) 2 (volume : Measure Pos)).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal_iff hδne
      (by simp : (0 : ENNReal) ≠ ⊤)).mpr hδtend
    simpa using h
  have hsum_ne_upper : ∀ n : ℕ, eLpNorm Q 2 (volume : Measure Pos) +
      eLpNorm (Q - hn n) 2 (volume : Measure Pos) ≠ ⊤ := by
    intro n
    rw [Ne, ENNReal.add_eq_top]
    push_neg
    exact ⟨hQne, hδne n⟩
  have hsum_ne_lower : ∀ n : ℕ,
      eLpNorm (Q - hn n) 2 (volume : Measure Pos) +
        eLpNorm (hn n) 2 (volume : Measure Pos) ≠ ⊤ := by
    intro n
    rw [Ne, ENNReal.add_eq_top]
    push_neg
    exact ⟨hδne n, hhnne n⟩
  have hupper_real : ∀ n : ℕ, (eLpNorm (hn n) 2 (volume : Measure Pos)).toReal ≤
      (eLpNorm Q 2 (volume : Measure Pos)).toReal +
        (eLpNorm (Q - hn n) 2 (volume : Measure Pos)).toReal := by
    intro n
    rw [← ENNReal.toReal_add hQne (hδne n)]
    exact ENNReal.toReal_mono (hsum_ne_upper n) (hupper n)
  have hlower_real : ∀ n : ℕ, (eLpNorm Q 2 (volume : Measure Pos)).toReal ≤
      (eLpNorm (Q - hn n) 2 (volume : Measure Pos)).toReal +
        (eLpNorm (hn n) 2 (volume : Measure Pos)).toReal := by
    intro n
    rw [← ENNReal.toReal_add (hδne n) (hhnne n)]
    exact ENNReal.toReal_mono (hsum_ne_lower n) (hlower n)
  have hlow_tend : Tendsto (fun n : ℕ =>
      (eLpNorm Q 2 (volume : Measure Pos)).toReal -
        (eLpNorm (Q - hn n) 2 (volume : Measure Pos)).toReal)
      atTop (𝓝 ((eLpNorm Q 2 (volume : Measure Pos)).toReal - 0)) :=
    tendsto_const_nhds.sub hδreal_tend
  have hhigh_tend : Tendsto (fun n : ℕ =>
      (eLpNorm Q 2 (volume : Measure Pos)).toReal +
        (eLpNorm (Q - hn n) 2 (volume : Measure Pos)).toReal)
      atTop (𝓝 ((eLpNorm Q 2 (volume : Measure Pos)).toReal + 0)) :=
    tendsto_const_nhds.add hδreal_tend
  have hφ_tend : Tendsto (fun n : ℕ =>
      (eLpNorm (hn n) 2 (volume : Measure Pos)).toReal) atTop
      (𝓝 (eLpNorm Q 2 (volume : Measure Pos)).toReal) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hlow_tend) (by simpa using hhigh_tend) ?_ ?_
    · intro n
      linarith [hlower_real n]
    · intro n
      exact hupper_real n
  exact (ENNReal.tendsto_toReal_iff hhnne hQne).mp hφ_tend

end VPFPChaos.Tracking.A2
