module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff

noncomputable def cbRad (x : ℝ) : ℝ := Real.sqrt (1+x^2)
noncomputable def cbBeta (x : ℝ) : ℝ := Real.exp (-cbRad x)
noncomputable def cbSlope (x : ℝ) : ℝ := x / cbRad x
noncomputable def cbSlopeD (x : ℝ) : ℝ := ((cbRad x)^3)⁻¹

theorem cbRad_pos (x : ℝ) : 0 < cbRad x := Real.sqrt_pos.2 (by positivity)
theorem cbRad_sq (x : ℝ) : cbRad x ^ 2 = 1+x^2 := Real.sq_sqrt (by positivity)
theorem cbRad_one (x : ℝ) : 1 ≤ cbRad x := by
  unfold cbRad
  exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
theorem cbRad_abs (x : ℝ) : |x| ≤ cbRad x := by
  unfold cbRad
  exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; linarith)
theorem cbSlope_abs (x : ℝ) : |cbSlope x| ≤ 1 := by
  rw [cbSlope,abs_div,abs_of_pos (cbRad_pos x),div_le_one (cbRad_pos x)]
  exact cbRad_abs x
theorem cbSlopeD_abs (x : ℝ) : |cbSlopeD x| ≤ 1 := by
  unfold cbSlopeD
  rw [abs_inv,abs_pow,abs_of_pos (cbRad_pos x)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (cbRad_one x))

theorem cbBeta_smooth : ContDiff ℝ (⊤ : ℕ∞) cbBeta := by
  exact Real.contDiff_exp.comp (((contDiff_const.add (contDiff_id.pow 2)).sqrt
    (fun x : ℝ => by positivity)).neg)
theorem cbBeta_positive (x : ℝ) : 0 < cbBeta x := Real.exp_pos _
theorem cbBeta_decay (x : ℝ) : cbBeta x ≤ Real.exp (-|x|) :=
  Real.exp_le_exp.2 (neg_le_neg (cbRad_abs x))

theorem cbRad_deriv (x : ℝ) : HasDerivAt cbRad (cbSlope x) x := by
  have h : HasDerivAt (fun x : ℝ => 1+x^2) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).const_add 1 using 1 <;> simp [id] <;> ring
  have h' := h.sqrt (show 1+x^2 ≠ 0 by positivity)
  unfold cbRad
  convert h' using 1
  unfold cbSlope cbRad
  field_simp [ne_of_gt (Real.sqrt_pos.2 (by positivity : 0<1+x^2))]

theorem cbSlope_deriv (x : ℝ) : HasDerivAt cbSlope (cbSlopeD x) x := by
  have h := (hasDerivAt_id x).div (cbRad_deriv x) (cbRad_pos x).ne'
  unfold cbSlope
  convert h using 1 <;> try rfl
  unfold cbSlope cbSlopeD
  have h₀ := (cbRad_pos x).ne'
  simp only [id_eq]
  field_simp [h₀]
  nlinarith [cbRad_sq x]

theorem cbSlopeD_deriv (x : ℝ) :
    HasDerivAt cbSlopeD (-3*x/(cbRad x)^5) x := by
  have h := ((cbRad_deriv x).pow 3).inv (pow_ne_zero _ (cbRad_pos x).ne')
  unfold cbSlopeD
  convert h using 1 <;> try rfl
  unfold cbSlope
  simp only [Pi.pow_apply]
  field_simp [(cbRad_pos x).ne']
  ring

theorem cbBeta_deriv (x : ℝ) : HasDerivAt cbBeta (-cbSlope x * cbBeta x) x := by
  unfold cbBeta
  convert (cbRad_deriv x).neg.exp using 1 <;> simp [mul_comm]

theorem cbBeta_second (x : ℝ) :
    HasDerivAt (deriv cbBeta) ((cbSlope x^2-cbSlopeD x)*cbBeta x) x := by
  have he : deriv cbBeta = fun x => -cbSlope x*cbBeta x := by
    funext x; exact (cbBeta_deriv x).deriv
  rw [he]
  convert (cbSlope_deriv x).neg.mul (cbBeta_deriv x) using 1 <;> simp [Pi.pow_apply,Pi.sub_apply,Pi.neg_apply] <;> ring

theorem cbBeta_third (x : ℝ) :
    HasDerivAt (deriv (deriv cbBeta))
      ((-cbSlope x^3+3*cbSlope x*cbSlopeD x+3*x/(cbRad x)^5)*cbBeta x) x := by
  have he : deriv (deriv cbBeta) = fun x => (cbSlope x^2-cbSlopeD x)*cbBeta x := by
    funext x; exact (cbBeta_second x).deriv
  rw [he]
  convert (((cbSlope_deriv x).pow 2).sub (cbSlopeD_deriv x)).mul (cbBeta_deriv x) using 1 <;> simp [Pi.pow_apply,Pi.sub_apply,Pi.neg_apply] <;> ring

theorem cbBeta_first_bound (x : ℝ) : |deriv cbBeta x| ≤ cbBeta x := by
  rw [(cbBeta_deriv x).deriv,abs_mul,abs_neg,abs_of_pos (cbBeta_positive x)]
  exact mul_le_of_le_one_left (cbBeta_positive x).le (cbSlope_abs x)

theorem cbBeta_second_bound (x : ℝ) : |deriv (deriv cbBeta) x| ≤ 2*cbBeta x := by
  rw [(cbBeta_second x).deriv,abs_mul,abs_of_pos (cbBeta_positive x)]
  apply mul_le_mul_of_nonneg_right _ (cbBeta_positive x).le
  calc
    _ ≤ |cbSlope x^2|+|cbSlopeD x| := abs_sub _ _
    _ ≤ 2 := by
      rw [abs_pow]
      have := pow_le_one₀ (abs_nonneg (cbSlope x)) (cbSlope_abs x) (n := 2)
      linarith [cbSlopeD_abs x]

theorem cbBeta_third_bound (x : ℝ) : |deriv (deriv (deriv cbBeta)) x| ≤ 7*cbBeta x := by
  rw [(cbBeta_third x).deriv,abs_mul,abs_of_pos (cbBeta_positive x)]
  apply mul_le_mul_of_nonneg_right _ (cbBeta_positive x).le
  have h₁ : |cbSlope x^3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (cbSlope_abs x)
  have h₂ : |3*cbSlope x*cbSlopeD x| ≤ 3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    calc
      _ ≤ ((3:ℝ)*1)*1 := mul_le_mul (mul_le_mul_of_nonneg_left (cbSlope_abs x) (by norm_num)) (cbSlopeD_abs x) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have h₃ : |3*x/(cbRad x)^5| ≤ 3 := by
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_pow,abs_of_pos (cbRad_pos x),
      div_le_iff₀ (pow_pos (cbRad_pos x) _)]
    have hp : cbRad x ≤ cbRad x^5 := by
      calc
        _ = cbRad x*1 := by ring
        _ ≤ cbRad x*cbRad x^4 := mul_le_mul_of_nonneg_left (one_le_pow₀ (cbRad_one x)) (cbRad_pos x).le
        _ = _ := by ring
    linarith [cbRad_abs x]
  calc
    _ ≤ |-cbSlope x^3+3*cbSlope x*cbSlopeD x| + |3*x/(cbRad x)^5| := abs_add_le _ _
    _ ≤ (|-cbSlope x^3|+|3*cbSlope x*cbSlopeD x|)+|3*x/(cbRad x)^5| := add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by rw [abs_neg]; linarith
end ChaosF.Proofs
