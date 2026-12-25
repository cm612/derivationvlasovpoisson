module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpTransport
public import RieszChaos.ProofsB.StrongProfile.SFKernel

/-!
# Riesz kernel against an exponential majorant

For `1 < α < 2`, the Riesz kernel `|x-y|^{-α}` is locally integrable in `ℝ³`
and bounded at infinity, so `y ↦ ‖K_α(x-y)‖ e^{-a‖y‖}` has a uniform `L¹`
bound in `x` for every `a > 0`.  This is the exponential-weight counterpart
of `spKernelIntegralBound`, used to check the field integrability of the
non-Gaussian transported density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

lemma spExp_kernel_exp_bound {α a : ℝ} (hα : 1 < α) (hα2 : α < 2) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖rieszKernel α (x - y)‖ * Real.exp (-a * ‖y‖)) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖rieszKernel α (x - y)‖ * Real.exp (-a * ‖y‖)) ≤ C) := by
  let g : Pos → ℝ := fun z => (Metric.ball (0 : Pos) 1).indicator (fun z : Pos => ‖z‖ ^ (-α)) z
  have hg_intOn : IntegrableOn (fun z : Pos => ‖z‖ ^ (-α)) (Metric.ball (0 : Pos) 1) volume :=
    CoulombCutoff.integrableOn_rpow_norm_ball (s := α) (by linarith) (by norm_num)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hg_intOn
  let G : Pos → ℝ := fun y => Real.exp (-a * ‖y‖)
  have hG_int : Integrable G volume := by simpa [G] using spExp_integrable_exp_neg_norm ha
  let C₁ : ℝ := ∫ z : Pos, g z
  have hC₁0 : 0 ≤ C₁ := integral_nonneg fun z => by
    simp only [g]
    by_cases hz : z ∈ Metric.ball (0 : Pos) 1
    · simp [g, hz]; positivity
    · simp [g, hz]
  let M : ℝ := ∫ y : Pos, G y
  have hM0 : 0 ≤ M := integral_nonneg fun y => (Real.exp_pos _).le
  have hC_total : 0 ≤ C₁ + M := by linarith
  have key : ∀ x : Pos,
      Integrable (fun y : Pos => ‖rieszKernel α (x - y)‖ * G y) volume ∧
      (∫ y : Pos, ‖rieszKernel α (x - y)‖ * G y) ≤ C₁ + M := by
    intro x
    let m : Pos → ℝ := fun y => g (x - y) + G y
    have hm_int : Integrable m volume := by
      have hg_shift : Integrable (fun y : Pos => g (x - y)) volume := by
        have := hg_int.comp_sub_left x
        simpa [Function.comp_def] using this
      exact hg_shift.add hG_int
    have hm_nonneg : ∀ y, 0 ≤ m y := by
      intro y
      have h1 : 0 ≤ g (x - y) := by
        simp only [g]
        by_cases hz : x - y ∈ Metric.ball (0 : Pos) 1
        · rw [Set.indicator_of_mem hz]; positivity
        · rw [Set.indicator_of_notMem hz]
      have h2 : 0 ≤ G y := (Real.exp_pos _).le
      exact add_nonneg h1 h2
    have hdom : ∀ y : Pos, ‖rieszKernel α (x - y)‖ * G y ≤ m y := by
      intro y
      by_cases hmem : y ∈ Metric.ball x 1
      · have hmem' : ‖x - y‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hmem
        have hz : x - y ∈ Metric.ball (0 : Pos) 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hmem'
        have h1 : ‖rieszKernel α (x - y)‖ ≤ ‖x - y‖ ^ (-α) := by
          by_cases hxy : x - y = 0
          · rw [hxy, rieszKernel_zero, norm_zero]
            exact Real.rpow_nonneg (le_refl 0) _
          · rw [norm_rieszKernel α hxy]
        have hgval : g (x - y) = ‖x - y‖ ^ (-α) := by
          simp [g, hz]
        have hGy : G y ≤ 1 := by
          simp only [G]
          exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖rieszKernel α (x - y)‖ * G y ≤ ‖x - y‖ ^ (-α) * G y := by gcongr
          _ ≤ ‖x - y‖ ^ (-α) * 1 := by gcongr
          _ = g (x - y) := by rw [hgval, mul_one]
          _ ≤ g (x - y) + G y := by linarith [hG0]
      · have hfar : 1 ≤ ‖x - y‖ := by
          simp only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hmem
          exact le_of_not_gt (by simpa [norm_sub_rev] using hmem)
        have hKle1 : ‖rieszKernel α (x - y)‖ ≤ 1 := by
          by_cases hxy : x - y = 0
          · rw [hxy, rieszKernel_zero]; simp
          · rw [norm_rieszKernel α hxy]
            exact Real.rpow_le_one_of_one_le_of_nonpos hfar (by linarith)
        have hg0 : 0 ≤ g (x - y) := by
          simp only [g]
          by_cases hz : x - y ∈ Metric.ball (0 : Pos) 1
          · rw [Set.indicator_of_mem hz]; positivity
          · rw [Set.indicator_of_notMem hz]
        have hG0 : 0 ≤ G y := (Real.exp_pos _).le
        calc ‖rieszKernel α (x - y)‖ * G y ≤ 1 * G y := by gcongr
          _ = G y := one_mul _
          _ ≤ g (x - y) + G y := by linarith
    have hmeas : AEStronglyMeasurable
        (fun y : Pos => ‖rieszKernel α (x - y)‖ * G y) volume := by
      have hK : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
        (RieszChaos.ProofsB.measurable_rieszKernel α).comp
          (measurable_const.sub measurable_id)
      have hGm : Measurable G := by
        simp only [G]
        exact Real.measurable_exp.comp (measurable_const.mul measurable_norm)
      exact (hK.norm.mul hGm).aestronglyMeasurable
    have hdom_norm : ∀ y : Pos,
        ‖‖rieszKernel α (x - y)‖ * G y‖ ≤ m y := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact hdom y
    have hint_le : Integrable (fun y : Pos => ‖rieszKernel α (x - y)‖ * G y) volume :=
      hm_int.mono' hmeas (Filter.Eventually.of_forall hdom_norm)
    have hmono := integral_mono hint_le hm_int hdom
    have hm_eq : (∫ y : Pos, m y) = C₁ + M := by
      simp only [m]
      rw [integral_add _ _]
      · congr 1
        · -- translation of the near-ball
          have htrans : (∫ y : Pos, g (x - y)) = ∫ z : Pos, g z :=
            integral_sub_left_eq_self g volume x
          exact htrans
      · have hg_shift : Integrable (fun y : Pos => g (x - y)) volume := by
          have := hg_int.comp_sub_left x
          simpa [Function.comp_def] using this
        exact hg_shift
      · exact hG_int
    exact ⟨hint_le, by linarith⟩
  refine ⟨C₁ + M, hC_total, fun x => (key x).1, fun x => (key x).2⟩

end RieszChaos.I1
