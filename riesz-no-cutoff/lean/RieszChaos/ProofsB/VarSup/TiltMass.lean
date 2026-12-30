module

public import RieszChaos.ProofsB.VarSup.SmoothData
public import RieszChaos.Proofs.Mass
public import RieszChaos.Information.PosteriorDefs

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
private theorem tilt_bracket_continuous : Continuous japaneseBracket := by
  unfold japaneseBracket phaseNormSq
  fun_prop

/-- The exponential bracket weight is integrable on phase space. -/
theorem varSup_exp_integrable :
    Integrable (fun z : Phase=>Real.exp (-japaneseBracket z)) := by
  have H := (RieszChaos.Proofs.pr_jb_rpow_integrable (r:=8) (by norm_num)).const_mul (Nat.factorial 8:ℝ)
  have hc := Real.continuous_exp.comp (continuous_neg.comp tilt_bracket_continuous)
  refine H.mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hj := japaneseBracket_pos z
  have hpow := Real.pow_div_factorial_le_exp (japaneseBracket z) hj.le 8
  have he : japaneseBracket z ^ (8:ℝ) = japaneseBracket z ^ (8:ℕ) := by
    rw [show (8:ℝ)=((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.exp_neg,Real.rpow_neg hj.le,he]
  have hp : 0<japaneseBracket z^8/(Nat.factorial 8:ℝ) := by positivity
  calc
    _ ≤ (japaneseBracket z^8/(Nat.factorial 8:ℝ))⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos _) hp).mpr hpow
    _ = _ := by field_simp

private theorem tilt_bounds (L : ℝ) {C : ℝ} {b : Phase → ℝ}
    (hb : ∀ z, |b z| ≤ C) (z : Phase) :
    Real.exp (-(1 + C)) * Real.exp (-japaneseBracket z) ≤ varSupTilt L b z ∧
    varSupTilt L b z ≤ Real.exp (1 + C) * Real.exp (-japaneseBracket z) := by
  have hs := abs_le.mp (Real.abs_sin_le_one (L * (velocity z) 0))
  have h := abs_le.mp (hb z)
  unfold varSupTilt
  rw [← Real.exp_add, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith [hs.1, h.1]),
    Real.exp_le_exp.mpr (by linarith [hs.2, h.2])⟩

/-- The tilt has positive finite mass and its normalization is a probability density. -/
theorem varSup_tilt_mass (L : ℝ) {C : ℝ} {b : Phase → ℝ}
    (hc : Continuous b) (hb : ∀ z, |b z| ≤ C) :
    Integrable (varSupTilt L b) ∧ 0 < (∫ z, varSupTilt L b z) ∧
      IsPositiveProbabilityDensity (varSupDatum L b) := by
  have hv : Continuous (fun z : Phase => (velocity z) 0) := by
    unfold velocity
    fun_prop
  have hcont : Continuous (varSupTilt L b) :=
    Real.continuous_exp.comp
      (((continuous_neg.comp tilt_bracket_continuous).add
        (Real.continuous_sin.comp (continuous_const.mul hv))).add hc)
  have hpos (z : Phase) : 0 < varSupTilt L b z := Real.exp_pos _
  have hi : Integrable (varSupTilt L b) := by
    refine (varSup_exp_integrable.const_mul (Real.exp (1 + C))).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hpos z).le]
    exact (tilt_bounds L hb z).2
  have hZ : 0 < ∫ z, varSupTilt L b z := integral_exp_pos hi
  refine ⟨hi, hZ, ⟨fun z => div_pos (hpos z) hZ, hi.div_const _, ?_⟩⟩
  unfold varSupDatum
  rw [integral_div, div_self hZ.ne']

/-- Bounded tilts share uniform upper and lower exponential bounds after normalization. -/
theorem varSup_datum_sandwich (C : ℝ) :
    ∃ c F : ℝ, 0 < c ∧ 0 < F ∧ ∀ (L : ℝ) (b : Phase → ℝ), Continuous b →
      (∀ z, |b z| ≤ C) → ∀ z,
        c * Real.exp (-japaneseBracket z) ≤ varSupDatum L b z ∧
        varSupDatum L b z ≤ F * Real.exp (-japaneseBracket z) := by
  let w (z : Phase) := Real.exp (-japaneseBracket z)
  let I := ∫ z, w z
  let lo := Real.exp (-(1 + C))
  let hi := Real.exp (1 + C)
  have hI : 0 < I := integral_exp_pos varSup_exp_integrable
  have hlo : 0 < lo := Real.exp_pos _
  have hhi : 0 < hi := Real.exp_pos _
  refine ⟨lo / (hi * I), hi / (lo * I), by positivity, by positivity, ?_⟩
  intro L b hc hb z
  obtain ⟨hint, hZ, -⟩ := varSup_tilt_mass L hc hb
  have hbound := tilt_bounds L hb
  have hZlo : lo * I ≤ ∫ y, varSupTilt L b y := by
    rw [← integral_const_mul]
    exact integral_mono (varSup_exp_integrable.const_mul lo) hint (fun y => (hbound y).1)
  have hZhi : (∫ y, varSupTilt L b y) ≤ hi * I := by
    rw [← integral_const_mul]
    exact integral_mono hint (varSup_exp_integrable.const_mul hi) (fun y => (hbound y).2)
  change lo / (hi * I) * w z ≤ varSupTilt L b z / (∫ y, varSupTilt L b y) ∧
    varSupTilt L b z / (∫ y, varSupTilt L b y) ≤ hi / (lo * I) * w z
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine ⟨?_, ?_⟩
  · calc
      lo * w z / (hi * I) ≤ lo * w z / (∫ y, varSupTilt L b y) :=
        div_le_div_of_nonneg_left (by positivity) hZ hZhi
      _ ≤ _ := div_le_div_of_nonneg_right (hbound z).1 hZ.le
  · calc
      _ ≤ hi * w z / (∫ y, varSupTilt L b y) :=
        div_le_div_of_nonneg_right (hbound z).2 hZ.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hlo hI) hZlo

end RieszChaos.ProofsB
