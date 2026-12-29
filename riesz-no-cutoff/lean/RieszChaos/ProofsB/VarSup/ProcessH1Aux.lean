module

public import RieszChaos.ProofsB.ECM1TimeIntegral
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.ProofsB.DensityBounds

@[expose] public section

open MeasureTheory Set
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

lemma varSup_h1_norm_le {α R : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hR : 0 < R)
    (y : Pos) : ‖regularisedKernel α χ R y‖ ≤ ‖rieszKernel α y‖ := by
  have harg : 0 ≤ ‖y‖ / R := by positivity
  rw [regularisedKernel_of_pos hR, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hχ.le_one harg))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ.nonneg harg))

lemma varSup_h1_field {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖regularisedRieszField α χ R f t x‖ ≤ C := by
  obtain ⟨M, hM, hρ⟩ := densityPackage_spatialDensity_uniform_bound hf.toC2
  obtain ⟨W, _, _, hWint, hW, _⟩ := exists_spatialMajorant hf.toC2
  refine ⟨M * (∫ y : Pos, pr_q α y) + ∫ y : Pos, W y, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hM (integral_nonneg (pr_q_nonneg α)))
      (integral_nonneg (fun y => (abs_nonneg _).trans (hW 0 ⟨le_rfl, by linarith [hf.hT]⟩ y)))
  intro R hR t ht x
  have hq : Integrable (fun y : Pos => pr_q α (x - y)) :=
    (pr_q_integrable hα).comp_sub_left x
  have hnorm : AEStronglyMeasurable
      (fun y : Pos => ‖spatialDensity f t y • regularisedKernel α χ R (x - y)‖)
      (volume : Measure Pos) :=
    ((spatialDensity_continuous hf.toC2 ht).smul
      ((pr_regKernel_continuous hα hχ hR).comp (continuous_const.sub continuous_id))).norm.aestronglyMeasurable
  have hbound : ∀ y : Pos, ‖spatialDensity f t y • regularisedKernel α χ R (x - y)‖
      ≤ M * pr_q α (x - y) + W y := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |spatialDensity f t y| * (pr_q α (x - y) + 1) :=
        mul_le_mul_of_nonneg_left ((varSup_h1_norm_le hχ hR _).trans
          (pr_norm_le_q_add_one hα _)) (abs_nonneg _)
      _ = |spatialDensity f t y| * pr_q α (x - y) + |spatialDensity f t y| := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (hρ t ht y) (pr_q_nonneg α _)) (hW t ht y)
  have hmajor := (hq.const_mul M).add hWint
  have hint : Integrable
      (fun y : Pos => ‖spatialDensity f t y • regularisedKernel α χ R (x - y)‖) :=
    hmajor.mono' hnorm (Filter.Eventually.of_forall fun y => by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hbound y)
  unfold regularisedRieszField
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hint hmajor hbound).trans_eq ?_)
  change (∫ y : Pos, M * pr_q α (x - y) + W y) = _
  rw [integral_add (hq.const_mul M) hWint, integral_const_mul, integral_sub_left_eq_self]

lemma varSup_h1_min {R d : ℝ} (hR : 0 < R) (hd : R ≤ d) :
    min (R⁻¹ ^ 2) (d⁻¹ ^ 2) = d⁻¹ ^ 2 :=
  min_eq_right (pow_le_pow_left₀ (inv_nonneg.mpr (hR.le.trans hd)) (inv_anti₀ hR hd) 2)

lemma varSup_h1_kernel_near {α R : ℝ} {χ : ℝ → ℝ} (hα : IsRieszExponent α)
    (h2 : α < 2) (hχ : SmoothCutoff χ) (hR : 0 < R) (y : Pos) (hy : ‖y‖ ≤ 1) :
    ‖regularisedKernel α χ R y‖ ≤ min (R⁻¹ ^ 2) (‖y‖⁻¹ ^ 2) := by
  by_cases h : ‖y‖ ≤ R
  · rw [regularisedKernel_of_pos hR,
      hχ.eq_one _ (by positivity) ((div_le_one hR).2 h), sub_self, zero_smul, norm_zero]
    positivity
  · have hp : 0 < ‖y‖ := hR.trans (lt_of_not_ge h)
    rw [varSup_h1_min hR (le_of_lt (lt_of_not_ge h))]
    refine (varSup_h1_norm_le hχ hR _).trans ((pr_norm_riesz_le hα _).trans ?_)
    calc
      ‖y‖ ^ (-α) ≤ ‖y‖ ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hp hy (by linarith)
      _ = _ := by rw [Real.rpow_neg hp.le, Real.rpow_two, inv_pow]

lemma varSup_h1_dist_min {R d : ℝ} (hR : 0 < R) (_hd : 0 ≤ d) :
    d * min (R⁻¹ ^ 2) (d⁻¹ ^ 2) ≤ R⁻¹ := by
  by_cases h : d ≤ R
  · calc
      _ ≤ R * R⁻¹ ^ 2 := mul_le_mul h (min_le_left _ _) (by positivity) hR.le
      _ = _ := by field_simp
  · have hp : 0 < d := hR.trans (lt_of_not_ge h)
    rw [varSup_h1_min hR (le_of_lt (lt_of_not_ge h))]
    calc
      _ = d⁻¹ := by field_simp
      _ ≤ _ := inv_anti₀ hR (le_of_lt (lt_of_not_ge h))

end RieszChaos.ProofsB
