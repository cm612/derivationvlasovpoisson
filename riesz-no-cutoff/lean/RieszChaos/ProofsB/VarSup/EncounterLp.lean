module

public import RieszChaos.ProofsB.VarSup.EncounterBump

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

lemma varSup_bump_memLp (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (a : Phase) :
    MemLp (varSupBumpAt m a) 2 μ := by
  refine MemLp.of_bound (varSup_bump_contDiff m a).continuous.aestronglyMeasurable
    ((m : ℝ) ^ 3) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (varSup_bump_nonneg m a z)]
  exact varSup_bump_le m a z

/-- The (L^2) class of a grid bump. -/
noncomputable def varSupRawLp (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (a : Phase) :
    Lp ℝ 2 μ :=
  (varSup_bump_memLp μ m a).toLp (varSupBumpAt m a)

/-- The grid bump with its mean subtracted in (L^2). -/
noncomputable def varSupBumpLp (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (a : Phase) :
    Lp ℝ 2 μ :=
  varSupRawLp μ m a - Lp.const 2 μ (∫ z, varSupBumpAt m a z ∂μ)

lemma varSup_raw_coe (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (a : Phase) :
    (varSupRawLp μ m a : Phase → ℝ) =ᵐ[μ] varSupBumpAt m a :=
  (varSup_bump_memLp μ m a).coeFn_toLp

lemma varSup_bump_coe (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (a : Phase) :
    (varSupBumpLp μ m a : Phase → ℝ) =ᵐ[μ]
      fun z => varSupBumpAt m a z - ∫ y, varSupBumpAt m a y ∂μ := by
  unfold varSupBumpLp
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [varSup_raw_coe μ m a,
    Lp.coeFn_const (p := 2) (μ := μ) (c := ∫ z, varSupBumpAt m a z ∂μ)] with z hz hc
  exact congrArg₂ (· - ·) hz hc

lemma varSup_bumpLp_centred (μ : Measure Phase) [IsProbabilityMeasure μ] (m : ℕ) (a : Phase) :
    (∫ z, varSupBumpLp μ m a z ∂μ) = 0 := by
  rw [integral_congr_ae (varSup_bump_coe μ m a)]
  rw [integral_sub ((varSup_bump_memLp μ m a).integrable (by norm_num)) (integrable_const _)]
  simp

private lemma lp_inner_eq_integral_mul {μ : Measure Phase} {u v : Lp ℝ 2 μ}
    {f g : Phase → ℝ} (hu : (u : Phase → ℝ) =ᵐ[μ] f) (hv : (v : Phase → ℝ) =ᵐ[μ] g) :
    inner ℝ u v = ∫ z, f z * g z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with z hzu hzv
  rw [hzu, hzv]
  simp [RCLike.inner_apply, mul_comm]

/-- The Gram entry of two centred grid bumps is their covariance under `μ`. -/
lemma varSup_bump_gram_entry (μ : Measure Phase) [IsProbabilityMeasure μ]
    (m : ℕ) (a b : Phase) :
    inner ℝ (varSupBumpLp μ m a) (varSupBumpLp μ m b) =
      (∫ z, varSupBumpAt m a z * varSupBumpAt m b z ∂μ) -
        (∫ z, varSupBumpAt m a z ∂μ) * (∫ z, varSupBumpAt m b z ∂μ) := by
  let Ma := ∫ z, varSupBumpAt m a z ∂μ
  let Mb := ∫ z, varSupBumpAt m b z ∂μ
  have ha := varSup_raw_coe μ m a
  have hb := varSup_raw_coe μ m b
  have hMa := Lp.coeFn_const (p := 2) (μ := μ) (c := Ma)
  have hMb := Lp.coeFn_const (p := 2) (μ := μ) (c := Mb)
  change inner ℝ (varSupRawLp μ m a - Lp.const 2 μ Ma)
    (varSupRawLp μ m b - Lp.const 2 μ Mb) = _ - Ma * Mb
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    lp_inner_eq_integral_mul ha hb, lp_inner_eq_integral_mul ha hMb,
    lp_inner_eq_integral_mul hMa hb, lp_inner_eq_integral_mul hMa hMb]
  simp only [Function.const_apply, integral_mul_const, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change _ - Ma * Mb - (Ma * Mb - Ma * Mb) = _ - Ma * Mb
  ring

end RieszChaos.ProofsB
