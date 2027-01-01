module

public import VPFPChaos.Tracking.A2.WeakBadSum

/-!
# A2: tools for the weak-type `(1,1)` estimate

Elementary Markov inequalities in `ENNReal` form and the extraction of the uniform
integrated Hörmander tail data from `trkA2_DKernelCLM_tail_uniform`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- `L²` Markov inequality in terms of `trkA2_lp 2`. -/
lemma trkA2_lintegral_markov_sq {F : Pos → Pos} (hFm : Measurable F) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (s ^ 2) * volume {y : Pos | s < ‖F y‖} ≤ (trkA2_lp 2 F) ^ 2 := by
  have hmeas : Measurable (fun y : Pos => ENNReal.ofReal (‖F y‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hFm.norm.pow_const 2)
  have hsub : {y : Pos | s < ‖F y‖} ⊆
      {y : Pos | ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal (‖F y‖ ^ 2)} := by
    intro y hy
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs.le (le_of_lt hy) 2)
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := (volume : Measure Pos))
    hmeas.aemeasurable (ENNReal.ofReal (s ^ 2))
  calc ENNReal.ofReal (s ^ 2) * volume {y : Pos | s < ‖F y‖}
      ≤ ENNReal.ofReal (s ^ 2) *
          volume {y : Pos | ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal (‖F y‖ ^ 2)} := by
        gcongr
    _ ≤ ∫⁻ y : Pos, ENNReal.ofReal (‖F y‖ ^ 2) := hmarkov
    _ = (trkA2_lp 2 F) ^ 2 := by
        rw [trkA2_lp_two_sq_eq_lintegral]
        simp

/-- `L¹` Markov inequality restricted to a measurable set. -/
lemma trkA2_lintegral_markov_inter {F : Pos → Pos} (hFm : Measurable F)
    {S : Set Pos} (hSm : MeasurableSet S) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal s * volume (S ∩ {y : Pos | s < ‖F y‖}) ≤
      ∫⁻ y in S, ENNReal.ofReal ‖F y‖ := by
  have hmeas : Measurable (fun y : Pos => ENNReal.ofReal ‖F y‖) :=
    ENNReal.measurable_ofReal.comp hFm.norm
  have hsub : S ∩ {y : Pos | s < ‖F y‖} ⊆
      {y : Pos | ENNReal.ofReal s ≤ ENNReal.ofReal ‖F y‖} ∩ S := by
    intro y hy
    exact ⟨ENNReal.ofReal_le_ofReal (le_of_lt hy.2), hy.1⟩
  have hsetmeas : MeasurableSet {y : Pos | ENNReal.ofReal s ≤ ENNReal.ofReal ‖F y‖} :=
    measurableSet_le measurable_const hmeas
  have hmarkov := mul_meas_ge_le_lintegral₀
    (μ := (volume : Measure Pos).restrict S) hmeas.aemeasurable.restrict (ENNReal.ofReal s)
  rw [Measure.restrict_apply hsetmeas] at hmarkov
  calc ENNReal.ofReal s * volume (S ∩ {y : Pos | s < ‖F y‖})
      ≤ ENNReal.ofReal s *
          volume ({y : Pos | ENNReal.ofReal s ≤ ENNReal.ofReal ‖F y‖} ∩ S) := by
        gcongr
    _ ≤ ∫⁻ y : Pos, ENNReal.ofReal ‖F y‖ ∂((volume : Measure Pos).restrict S) := hmarkov
    _ = ∫⁻ y in S, ENNReal.ofReal ‖F y‖ := rfl

/-- From a uniform majorant on the complement of the dilated ball we obtain both
integrability and the integral bound for the kernel difference. -/
lemma trkA2_tail_data_of_uniform {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {CT : ℝ}
    (hUnif : ∀ (c : Pos) (ρ : ℝ), 0 < ρ →
      ∃ H : Pos → ℝ, Integrable H (volume : Measure Pos) ∧ (∀ y : Pos, 0 ≤ H y) ∧
        (∫ y : Pos, H y ∂(volume : Measure Pos)) ≤ CT ∧
        ∀ (z y : Pos), ‖z - c‖ ≤ 2 * ρ → y ∈ (closedBall c (64 * ρ))ᶜ →
          ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - c)‖ ≤ H y) :
    ∀ (c z : Pos) (ρ : ℝ), 0 < ρ → ‖z - c‖ ≤ 2 * ρ →
      IntegrableOn (fun y : Pos =>
          ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - c)‖)
        (closedBall c (64 * ρ))ᶜ (volume : Measure Pos) ∧
      (∫ y in (closedBall c (64 * ρ))ᶜ,
          ‖trkA2_DKernelCLM φ a (y - z) -
            trkA2_DKernelCLM φ a (y - c)‖ ∂(volume : Measure Pos)) ≤ CT := by
  intro c z ρ hρ hzc
  obtain ⟨H, hHint, hHnn, hHle, hHdom⟩ := hUnif c ρ hρ
  set S : Set Pos := (closedBall c (64 * ρ))ᶜ with hSdef
  have hSmeas : MeasurableSet S := measurableSet_closedBall.compl
  have hcont : Continuous (fun y : Pos =>
      ‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - c)‖) := by
    have hk : Continuous (trkA2_DKernelCLM φ a) := trkA2_DKernelCLM_continuous hφ ha
    have h1 : Continuous (fun y : Pos => trkA2_DKernelCLM φ a (y - z)) :=
      hk.comp (continuous_id.sub continuous_const)
    have h2 : Continuous (fun y : Pos => trkA2_DKernelCLM φ a (y - c)) :=
      hk.comp (continuous_id.sub continuous_const)
    exact (h1.sub h2).norm
  have hint : IntegrableOn (fun y : Pos =>
      ‖trkA2_DKernelCLM φ a (y - z) - trkA2_DKernelCLM φ a (y - c)‖) S
      (volume : Measure Pos) := by
    refine Integrable.mono' hHint.integrableOn
      (hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    refine (ae_restrict_iff' hSmeas).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hHdom z y hzc hy
  have hmono : (∫ y in S,
        ‖trkA2_DKernelCLM φ a (y - z) -
          trkA2_DKernelCLM φ a (y - c)‖ ∂(volume : Measure Pos)) ≤
      ∫ y in S, H y ∂(volume : Measure Pos) := by
    refine setIntegral_mono_on hint hHint.integrableOn hSmeas ?_
    intro y hy
    exact hHdom z y hzc hy
  have hleall : (∫ y in S, H y ∂(volume : Measure Pos)) ≤
      ∫ y : Pos, H y ∂(volume : Measure Pos) :=
    setIntegral_le_integral hHint (Filter.Eventually.of_forall hHnn)
  exact ⟨hint, hmono.trans (hleall.trans hHle)⟩

end VPFPChaos.Tracking.A2
