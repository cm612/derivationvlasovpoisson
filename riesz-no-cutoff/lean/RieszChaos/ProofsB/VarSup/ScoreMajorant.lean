module

public import RieszChaos.ProofsB.VarSup.ScoreLine
public import RieszChaos.Proofs.PulledBackContinuity2

/-! # Integrable density and Riesz majorants for parameter scores -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Proofs
open scoped ENNReal

private theorem varSup_envelope_meas :
    Measurable (fun z : Phase => japaneseBracket z ^ (-(8 : ℝ))) := by
  have h : Continuous japaneseBracket := by
    unfold japaneseBracket phaseNormSq
    fun_prop
  exact h.measurable.pow_const _

theorem varSup_envelope_integrable :
    Integrable (fun z : Phase => japaneseBracket z ^ (-(8 : ℝ))) := by
  let e : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hw : Integrable (fun x : Pos => ‖e‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
    simpa only [he, one_mul] using
      (integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num))
  refine pr_integrable_of_G_bound (G := fun _ => e) hw varSup_envelope_meas.aestronglyMeasurable
    (M := 1) zero_le_one (fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos z).le _), he, one_mul, one_mul]

theorem varSup_kernel_envelope {α : ℝ} (hα : 2 < α ∧ α < 3) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Pos,
      Integrable (fun z : Phase => japaneseBracket z ^ (-(8 : ℝ)) * ‖rieszKernel α (x - z.1)‖) ∧
      (∫ z : Phase, japaneseBracket z ^ (-(8 : ℝ)) * ‖rieszKernel α (x - z.1)‖) ≤ R := by
  let g : ℝ → Phase → ℝ := fun _ z => japaneseBracket z ^ (-(8 : ℝ))
  have hgpos (z : Phase) : 0 < g 0 z := Real.rpow_pos_of_pos (japaneseBracket_pos z) _
  have hgdec (z : Phase) : japaneseBracket z ^ 8 * ‖g 0 z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hgpos z).le]
    change japaneseBracket z ^ (8 : ℕ) * japaneseBracket z ^ (-(8 : ℝ)) ≤ 1
    rw [← Real.rpow_natCast, ← Real.rpow_add (japaneseBracket_pos z)]
    norm_num
  obtain ⟨R, hR, hfield⟩ := varSup_field_row hα 1 zero_le_one
  have hrow := (hfield g 0 varSup_envelope_meas hgpos hgdec).1
  refine ⟨R.toReal, ENNReal.toReal_nonneg, fun x => ?_⟩
  let w (z : Phase) := g 0 z * ‖rieszKernel α (x - z.1)‖
  have hw : Measurable w :=
    varSup_envelope_meas.mul ((pr_rieszKernel_measurable α).comp
      (measurable_const.sub measurable_fst)).norm
  have hwpos (z : Phase) : 0 ≤ w z := mul_nonneg (hgpos z).le (norm_nonneg _)
  have hsing : Measurable (fun z : Phase => varSupSing α x z.1) :=
    (varSupSing_meas α).of_uncurry_left.comp measurable_fst
  have hdom (y : Pos) : ENNReal.ofReal ‖rieszKernel α (x - y)‖ ≤ varSupSing α x y := by
    unfold varSupSing
    by_cases hxy : x - y = 0
    · simp [hxy, rieszKernel_zero]
    · rw [norm_rieszKernel α hxy]
      exact le_add_left le_rfl
  have hlin : (∫⁻ z, ENNReal.ofReal (w z)) ≤ R := by
    have h := hrow x
    change (∫⁻ z : Phase, varSupSing α x z.1
      ∂volume.withDensity (fun z => ENNReal.ofReal (g 0 z))) ≤ R at h
    rw [lintegral_withDensity_eq_lintegral_mul _ varSup_envelope_meas.ennreal_ofReal hsing] at h
    refine (lintegral_mono (g := fun z : Phase =>
      ENNReal.ofReal (g 0 z) * varSupSing α x z.1) ?_).trans h
    intro z
    change ENNReal.ofReal (w z) ≤ ENNReal.ofReal (g 0 z) * varSupSing α x z.1
    unfold w
    rw [ENNReal.ofReal_mul (hgpos z).le]
    exact mul_le_mul_right (hdom z.1) _
  have hi : Integrable w := by
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    change (∫⁻ z, ‖w z‖ₑ) < ⊤
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hwpos _)]
    exact hlin.trans_lt hR
  refine ⟨hi, ?_⟩
  change (∫ z, w z) ≤ R.toReal
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hwpos) hw.aestronglyMeasurable]
  exact ENNReal.toReal_mono hR.ne hlin

end RieszChaos.ProofsB
