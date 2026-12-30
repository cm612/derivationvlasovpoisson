module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernel
public import RieszChaos.ProofsB.StrongProfile.SFKernelDiff

/-!
# Exponential-weight Riesz kernel bounds and the datum's Lipschitz bound

For `1 < α < 2` and `a > 0`:
* `spExpKernelPowExpBound`: the singular power `‖x - y‖ ^ (-(1 + α))` is
  integrable against `exp (-a * ‖y‖)` with a bound uniform in `x`;
* `spExpKernelDerivExpBound`: the same for `‖fderiv (rieszKernel α) (x - y)‖`
  (exponential-weight counterpart of `spKernelDerivIntegralBound`);
* `spExpKernelLipExpBound`: the kernel difference bound
  `∫ ‖K(x - y) - K(x' - y)‖ exp (-a * ‖y‖) dy ≤ C * ‖x - x'‖`.

These are the non-Gaussian replacements for the Gaussian-weight bounds used
in `SFKernel`/`SFFieldMapBounds`.  We also record the weighted Lipschitz
bound `spExpDatumSubLe` for the datum `spExpDatum = Z⁻¹ exp (-⟨z⟩)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-! ## Exponential power and derivative kernel bounds -/

/-- Exponential-weight version of `spKernelPowerIntegralBound`. -/
lemma spExpKernelPowExpBound {α a : ℝ} (hα : 1 < α) (hα2 : α < 2) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖))) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖))) ≤ C) := by
  let f : Pos → ℝ := fun z =>
    (Metric.ball (0 : Pos) 1).indicator (fun z : Pos => ‖z‖ ^ (-(1 + α))) z
  have hfOn : IntegrableOn (fun z : Pos => ‖z‖ ^ (-(1 + α)))
      (Metric.ball (0 : Pos) 1) volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := 1 + α) (by linarith) (by norm_num)
  have hf : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hfOn
  let G : Pos → ℝ := fun y => Real.exp (-(a * ‖y‖))
  have hG : Integrable G volume := spExp_integrable_exp_neg_norm ha
  let C₁ : ℝ := ∫ z : Pos, f z
  have hC₁0 : 0 ≤ C₁ := integral_nonneg fun z => by
    by_cases hz : z ∈ Metric.ball (0 : Pos) 1
    · simp only [f, Set.indicator_of_mem hz]
      exact Real.rpow_nonneg (norm_nonneg _) _
    · simp only [f, Set.indicator_of_notMem hz]
      exact le_rfl
  let M : ℝ := ∫ y : Pos, G y
  have hM0 : 0 ≤ M := integral_nonneg fun y => (Real.exp_pos _).le
  have hCtot : 0 ≤ C₁ + M := by linarith
  have key : ∀ x : Pos,
      Integrable (fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖))) volume ∧
      (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖))) ≤ C₁ + M := by
    intro x
    have hfshift : Integrable (fun y : Pos => f (x - y)) volume := by
      have := hf.comp_sub_left x
      simpa [Function.comp_def] using this
    let m : Pos → ℝ := fun y => f (x - y) + G y
    have hm : Integrable m volume := hfshift.add hG
    have hdom : ∀ y : Pos, ‖‖x - y‖ ^ (-(1 + α)) * G y‖ ≤ m y := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.exp_pos _).le)]
      by_cases hmem : y ∈ Metric.ball x 1
      · have hmem' : ‖x - y‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hmem
        have hz : x - y ∈ Metric.ball (0 : Pos) 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hmem'
        have hfval : f (x - y) = ‖x - y‖ ^ (-(1 + α)) := by
          simp [f, hz]
        have hexp : G y ≤ 1 := by
          simp only [G]
          exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖x - y‖ ^ (-(1 + α)) * G y ≤ ‖x - y‖ ^ (-(1 + α)) * 1 := by gcongr
          _ = f (x - y) := by rw [hfval, mul_one]
          _ ≤ f (x - y) + G y := by linarith
      · have hfar : 1 ≤ ‖x - y‖ := by
          simp only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hmem
          exact le_of_not_gt (by simpa [norm_sub_rev] using hmem)
        have hp : ‖x - y‖ ^ (-(1 + α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hfar (by linarith)
        have hf0 : 0 ≤ f (x - y) := by
          by_cases hz : x - y ∈ Metric.ball (0 : Pos) 1
          · simp only [f, Set.indicator_of_mem hz]
            exact Real.rpow_nonneg (norm_nonneg _) _
          · simp only [f, Set.indicator_of_notMem hz]
            exact le_rfl
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖x - y‖ ^ (-(1 + α)) * G y ≤ 1 * G y := by gcongr
          _ = G y := one_mul _
          _ ≤ f (x - y) + G y := by linarith
    have hmeas : AEStronglyMeasurable
        (fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * G y) volume := by
      have h1 : Measurable (fun y : Pos => ‖x - y‖ ^ (-(1 + α))) := by
        have hnorm : Measurable (fun y : Pos => ‖x - y‖) :=
          measurable_norm.comp (measurable_const.sub measurable_id)
        exact hnorm.pow_const _
      have h2 : Measurable G := by
        simp only [G]
        exact Real.measurable_exp.comp
          ((measurable_const.mul measurable_norm : Measurable fun y : Pos => a * ‖y‖).neg)
      exact (h1.mul h2).aestronglyMeasurable
    have hint : Integrable (fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * G y) volume :=
      hm.mono' hmeas (Filter.Eventually.of_forall hdom)
    have hdom' : ∀ y : Pos, ‖x - y‖ ^ (-(1 + α)) * G y ≤ m y := by
      intro y
      have h0 : 0 ≤ ‖x - y‖ ^ (-(1 + α)) * G y :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
      have := hdom y
      rwa [Real.norm_eq_abs, abs_of_nonneg h0] at this
    have hmono := integral_mono hint hm hdom'
    have hm_eq : (∫ y : Pos, m y) = C₁ + M := by
      simp only [m]
      rw [integral_add _ _]
      · congr 1
        · exact integral_sub_left_eq_self f volume x
      · exact hfshift
      · exact hG
    exact ⟨hint, by linarith⟩
  refine ⟨C₁ + M, hCtot, fun x => (key x).1, fun x => (key x).2⟩

/-- Exponential-weight version of `spKernelDerivIntegralBound`. -/
lemma spExpKernelDerivExpBound {α a : ℝ} (hα : 1 < α) (hα2 : α < 2) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) ≤ C) := by
  let g : Pos → ℝ := fun z =>
    (Metric.ball (0 : Pos) 1).indicator (fun z : Pos => (2 + α) * ‖z‖ ^ (-(1 + α))) z
  have hbaseOn : IntegrableOn (fun z : Pos => ‖z‖ ^ (-(1 + α)))
      (Metric.ball (0 : Pos) 1) volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := 1 + α) (by linarith) (by norm_num)
  have hg : Integrable g volume := by
    have h := hbaseOn.const_mul (2 + α)
    exact (integrable_indicator_iff measurableSet_ball).mpr h
  let G : Pos → ℝ := fun y => Real.exp (-(a * ‖y‖))
  have hG : Integrable G volume := spExp_integrable_exp_neg_norm ha
  let C₁ : ℝ := ∫ z : Pos, g z
  have hC₁0 : 0 ≤ C₁ := integral_nonneg fun z => by
    by_cases hz : z ∈ Metric.ball (0 : Pos) 1
    · simp only [g, Set.indicator_of_mem hz]
      have hαpos : 0 < α := by linarith
      positivity
    · simp only [g, Set.indicator_of_notMem hz]
      exact le_rfl
  let M : ℝ := ∫ y : Pos, G y
  have hM0 : 0 ≤ M := integral_nonneg fun y => (Real.exp_pos _).le
  have hCtot : 0 ≤ C₁ + (2 + α) * M := by
    have hαpos : 0 < α := by linarith
    nlinarith
  have key : ∀ x : Pos,
      Integrable (fun y : Pos =>
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) volume ∧
      (∫ y : Pos,
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(a * ‖y‖))) ≤ C₁ + (2 + α) * M := by
    intro x
    let m : Pos → ℝ := fun y => g (x - y) + (2 + α) * G y
    have hm : Integrable m volume := by
      have hgshift : Integrable (fun y : Pos => g (x - y)) volume := by
        have := hg.comp_sub_left x
        simpa [Function.comp_def] using this
      exact hgshift.add (hG.const_mul (2 + α))
    have hdom_ae : ∀ᵐ y : Pos ∂(volume : Measure Pos),
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y ≤ m y := by
      have hne : ∀ᵐ y : Pos ∂(volume : Measure Pos), y ≠ x := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne] with y hy
      have hz_ne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      by_cases hmem : y ∈ Metric.ball x 1
      · have hmem' : ‖x - y‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hmem
        have hz : x - y ∈ Metric.ball (0 : Pos) 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hmem'
        have hder := RieszChaos.ProofsB.norm_fderiv_rieszKernel_le hα hz_ne
        have hgval : g (x - y) = (2 + α) * ‖x - y‖ ^ (-(1 + α)) := by
          simp [g, hz]
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y
            ≤ (2 + α) * ‖x - y‖ ^ (-(1 + α)) * G y := by
              exact mul_le_mul_of_nonneg_right hder hG0
          _ = g (x - y) * G y := by rw [hgval]
          _ ≤ g (x - y) * 1 := by
              have hg0 : 0 ≤ g (x - y) := by
                simp only [g, Set.indicator_of_mem hz]
                have hαpos : 0 < α := by linarith
                positivity
              exact mul_le_mul_of_nonneg_left (by
                simp only [G]
                exact Real.exp_le_one_iff.mpr (by
                  have h0 : (0 : ℝ) ≤ a * ‖y‖ := mul_nonneg ha.le (norm_nonneg y)
                  linarith)) hg0
          _ = g (x - y) := mul_one _
          _ ≤ g (x - y) + (2 + α) * G y := by
              have hαpos : 0 < α := by linarith
              have hG0' : 0 ≤ G y := hG0
              nlinarith [hG0']
      · have hfar : 1 ≤ ‖x - y‖ := by
          simp only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hmem
          exact le_of_not_gt (by simpa [norm_sub_rev] using hmem)
        have hder := RieszChaos.ProofsB.norm_fderiv_rieszKernel_le hα hz_ne
        have hrp : ‖x - y‖ ^ (-(1 + α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hfar (by linarith)
        have hg0 : 0 ≤ g (x - y) := by
          by_cases hz : x - y ∈ Metric.ball (0 : Pos) 1
          · simp only [g, Set.indicator_of_mem hz]
            positivity
          · simp only [g, Set.indicator_of_notMem hz]
            exact le_rfl
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        have hαpos : 0 < α := by linarith
        calc ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y
            ≤ (2 + α) * ‖x - y‖ ^ (-(1 + α)) * G y :=
              mul_le_mul_of_nonneg_right hder hG0
          _ ≤ (2 + α) * 1 * G y := by gcongr
          _ = (2 + α) * G y := by ring
          _ ≤ g (x - y) + (2 + α) * G y := by linarith
    have hmeas : AEStronglyMeasurable
        (fun y : Pos => ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y) volume := by
      have hK : Measurable (fun y : Pos => fderiv ℝ (rieszKernel α) (x - y)) :=
        (measurable_fderiv ℝ (rieszKernel α)).comp (measurable_const.sub measurable_id)
      have h2 : Measurable G := by
        simp only [G]
        exact Real.measurable_exp.comp
          ((measurable_const.mul measurable_norm : Measurable fun y : Pos => a * ‖y‖).neg)
      exact (hK.norm.mul h2).aestronglyMeasurable
    have hdom_ae_norm : ∀ᵐ y : Pos ∂(volume : Measure Pos),
        ‖‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y‖ ≤ m y := by
      filter_upwards [hdom_ae] with y hy
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact hy
    have hint : Integrable (fun y : Pos =>
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * G y) volume :=
      hm.mono' hmeas hdom_ae_norm
    have hmono := integral_mono_ae hint hm hdom_ae
    have hm_eq : (∫ y : Pos, m y) = C₁ + (2 + α) * M := by
      simp only [m]
      rw [integral_add _ _]
      · congr 1
        · exact integral_sub_left_eq_self g volume x
        · exact integral_const_mul (2 + α) G
      · have hgshift : Integrable (fun y : Pos => g (x - y)) volume := by
          have := hg.comp_sub_left x
          simpa [Function.comp_def] using this
        exact hgshift
      · exact hG.const_mul (2 + α)
    exact ⟨hint, by linarith⟩
  refine ⟨C₁ + (2 + α) * M, hCtot, fun x => (key x).1, fun x => (key x).2⟩

/-- Lipschitz bound for the Riesz kernel against an exponential majorant,
with integrability of the majorised kernel difference. -/
lemma spExpKernelLipExpBound {α a : ℝ} (hα : 1 < α) (hα2 : α < 2) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x x' : Pos, Integrable (fun y : Pos =>
        ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
          Real.exp (-(a * ‖y‖))) volume) ∧
      ∀ x x' : Pos,
        (∫ y : Pos, ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
            Real.exp (-(a * ‖y‖))) ≤ C * ‖x - x'‖ := by
  obtain ⟨Cp, hCp0, hCpint, hCp⟩ := spExpKernelPowExpBound hα hα2 ha
  have hαpos : 0 < α := by linarith
  have hCcoef0 : 0 ≤ (2 * α + 6) * (2 * Cp) := by positivity
  have hpt : ∀ (x x' : Pos) (y : Pos),
      ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ * Real.exp (-(a * ‖y‖)) ≤
        (2 * α + 6) * ‖x - x'‖ *
          ((‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) := by
    intro x x' y
    have hsub := norm_rieszKernel_sub_le (α := α) (by linarith) (x - y) (x' - y)
    have hdiff : (x - y) - (x' - y) = x - x' := by abel
    rw [hdiff] at hsub
    have hnn : 0 ≤ Real.exp (-(a * ‖y‖)) := (Real.exp_pos _).le
    calc ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ * Real.exp (-(a * ‖y‖))
        ≤ ((2 * α + 6) * ‖x - x'‖ *
            (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α)))) * Real.exp (-(a * ‖y‖)) :=
          mul_le_mul_of_nonneg_right hsub hnn
      _ = (2 * α + 6) * ‖x - x'‖ *
            ((‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) := by
          ring
  have hmajor_int : ∀ x x' : Pos, Integrable (fun y : Pos =>
      (2 * α + 6) * ‖x - x'‖ *
        ((‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖)))) volume := by
    intro x x'
    have h1 := hCpint x
    have h2 := hCpint x'
    have hsum : Integrable (fun y : Pos =>
        (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) volume := by
      have heq : (fun y : Pos =>
          (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) =
          fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖)) +
            ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖)) := by
        funext y; ring
      rw [heq]
      exact h1.add h2
    exact hsum.const_mul _
  have hmeas : ∀ x x' : Pos, AEStronglyMeasurable (fun y : Pos =>
      ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ * Real.exp (-(a * ‖y‖))) volume := by
    intro x x'
    have hK : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
      (RieszChaos.ProofsB.measurable_rieszKernel α).comp
        (measurable_const.sub measurable_id)
    have hK' : Measurable (fun y : Pos => rieszKernel α (x' - y)) :=
      (RieszChaos.ProofsB.measurable_rieszKernel α).comp
        (measurable_const.sub measurable_id)
    have h2 : Measurable (fun y : Pos => Real.exp (-(a * ‖y‖))) :=
      Real.measurable_exp.comp
        ((measurable_const.mul measurable_norm : Measurable fun y : Pos => a * ‖y‖).neg)
    exact ((hK.sub hK').norm.mul h2).aestronglyMeasurable
  have hint : ∀ x x' : Pos, Integrable (fun y : Pos =>
      ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ * Real.exp (-(a * ‖y‖))) volume := by
    intro x x'
    refine (hmajor_int x x').mono' (hmeas x x') (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    exact hpt x x' y
  refine ⟨(2 * α + 6) * (2 * Cp), hCcoef0, hint, fun x x' => ?_⟩
  have hstep : (∫ y : Pos, ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
        Real.exp (-(a * ‖y‖))) ≤
      ∫ y : Pos, (2 * α + 6) * ‖x - x'‖ *
        ((‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) :=
    integral_mono (hint x x') (hmajor_int x x') (hpt x x')
  have hle : (∫ y : Pos,
      (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) ≤ 2 * Cp := by
    have heq2 : (fun y : Pos =>
        (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) =
        fun y : Pos => ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖)) +
          ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖)) := by
      funext y; ring
    have heq : (∫ y : Pos,
        (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) =
        (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖))) +
          (∫ y : Pos, ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(a * ‖y‖))) := by
      rw [heq2, integral_add (hCpint x) (hCpint x')]
    rw [heq]
    linarith [hCp x, hCp x']
  have hcoef : 0 ≤ (2 * α + 6) * ‖x - x'‖ := by positivity
  calc (∫ y : Pos, ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ * Real.exp (-(a * ‖y‖)))
      ≤ (2 * α + 6) * ‖x - x'‖ *
          (∫ y : Pos,
            (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) * Real.exp (-(a * ‖y‖))) := by
        rw [← integral_const_mul]
        exact hstep
    _ ≤ (2 * α + 6) * ‖x - x'‖ * (2 * Cp) := mul_le_mul_of_nonneg_left hle hcoef
    _ = (2 * α + 6) * (2 * Cp) * ‖x - x'‖ := by ring


end RieszChaos.I1
