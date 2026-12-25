module

public import RieszChaos.ProofsB.VarSup.Envelope

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- The inverse eighth power of the Japanese bracket is integrable in phase space. -/
theorem varSup_bracket_integrable :
    Integrable (fun z : Phase => (japaneseBracket z ^ 8)⁻¹) volume := by
  have : (volume : Measure Phase).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hDim : (Module.finrank ℝ Phase : ℝ) < 8 := by
    norm_num [Module.finrank_prod]
  have hI := integrable_rpow_neg_one_add_norm_sq (E := Phase)
    (μ := (volume : Measure Phase)) (r := 8) hDim
  apply hI.mono'
  · have hMeas : Continuous (fun z : Phase => (japaneseBracket z ^ 8)⁻¹) := by
      apply Continuous.inv₀
      · unfold japaneseBracket phaseNormSq
        fun_prop
      · exact fun z => pow_ne_zero _ (japaneseBracket_pos z).ne'
    exact hMeas.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have hNorm : ‖z‖ ^ 2 ≤ phaseNormSq z := by
      rw [Prod.norm_def, phaseNormSq_def]
      rcases max_choice ‖z.1‖ ‖z.2‖ with hz | hz <;> rw [hz] <;> linarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos z).le _)),
      show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, japaneseBracket_sq,
      show -(8 : ℝ) / 2 = -(4 : ℝ) by norm_num, Real.rpow_neg (by positivity), ← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- A derivative with tenth-power decay has finite mass and finite first velocity moment. -/
theorem varSup_rapid_moment {f : Phase → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, japaneseBracket z ^ 10 * ‖iteratedFDeriv ℝ 1 f z‖ ≤ C) :
    (∫⁻ x, ‖fderiv ℝ f x‖ₑ * ‖x.2‖ₑ) < ⊤ ∧ (∫⁻ x, ‖fderiv ℝ f x‖ₑ) < ⊤ := by
  have hI := varSup_bracket_integrable.const_mul C
  have hFin := (hasFiniteIntegral_iff_eNorm.mp hI.hasFiniteIntegral)
  have hbound (x : Phase) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ japaneseBracket x ^ 2) :
      ‖fderiv ℝ f x‖ₑ * ENNReal.ofReal a ≤ ‖C * (japaneseBracket x ^ 8)⁻¹‖ₑ := by
    have h' := h x
    rw [norm_iteratedFDeriv_one] at h'
    have hb : 0 < japaneseBracket x ^ 8 := pow_pos (japaneseBracket_pos x) _
    rw [← ofReal_norm (fderiv ℝ f x), ← ENNReal.ofReal_mul (norm_nonneg _),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hc (inv_nonneg.mpr hb.le))]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hb).2
    calc
      _ ≤ ‖fderiv ℝ f x‖ * japaneseBracket x ^ 2 * japaneseBracket x ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' (norm_nonneg _)) hb.le
      _ = japaneseBracket x ^ 10 * ‖fderiv ℝ f x‖ := by ring
      _ ≤ C := h'
  constructor
  · refine (lintegral_mono fun x => ?_).trans_lt hFin
    rw [← ofReal_norm x.2]
    apply hbound x _ (norm_nonneg _)
    rw [japaneseBracket_sq, phaseNormSq_def]
    nlinarith [sq_nonneg (‖x.2‖ - 1), sq_nonneg ‖x.1‖]
  · refine (lintegral_mono fun x => ?_).trans_lt hFin
    simpa only [ENNReal.ofReal_one, mul_one] using
      hbound x 1 zero_le_one (one_le_pow₀ (one_le_japaneseBracket x))

end RieszChaos.ProofsB
