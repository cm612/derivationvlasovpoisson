module

public import RieszChaos.ProofsB.Lead.TnsGauss1

@[expose] public section
open MeasureTheory Set Real
namespace RieszChaos.ProofsB

/-- One-dimensional Gaussian `e^{-b t^2}`. -/
noncomputable def tns_e0 (b t : ℝ) : ℝ := exp (-b * t ^ 2)
/-- `t e^{-b t^2}`. -/
noncomputable def tns_e1 (b t : ℝ) : ℝ := t * exp (-b * t ^ 2)
/-- `t^2 e^{-b t^2}`. -/
noncomputable def tns_e2 (b t : ℝ) : ℝ := t ^ 2 * exp (-b * t ^ 2)

/-- Three-dimensional Gaussian on coordinates. -/
noncomputable def tns_E3 (b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  tns_e0 b (x 0) * tns_e0 b (x 1) * tns_e0 b (x 2)

lemma tns_inner_sum (a z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ a z = ∑ i, a i * z i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

lemma tns_t2 (z : EuclideanSpace ℝ (Fin 3)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma tns_t3 (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ z, f z = ∫ x : Fin 3 → ℝ, f (WithLp.toLp 2 x) := by
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.integral_comp'
    f).symm

lemma tns_t4 (f g h : ℝ → ℝ) :
    ∫ x : Fin 3 → ℝ, f (x 0) * g (x 1) * h (x 2) = (∫ t, f t) * (∫ t, g t) * (∫ t, h t) := by
  have := integral_fintype_prod_eq_prod (ι := Fin 3) (E := fun _ => ℝ)
    (fun i => ![f, g, h] i) (μ := fun _ => volume)
  rw [volume_pi]
  simpa [Fin.prod_univ_three, mul_assoc] using this

lemma tns_P_int (f g h : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    Integrable (fun x : Fin 3 → ℝ => f (x 0) * g (x 1) * h (x 2)) := by
  have := Integrable.fintype_prod (ι := Fin 3) (f := fun i => ![f, g, h] i)
    (μ := fun _ => volume) (E := ℝ) (fun i => by fin_cases i <;> simpa)
  rw [← volume_pi] at this
  simpa [Fin.prod_univ_three, mul_assoc] using this

lemma tns_sqrt_div_eq {b : ℝ} (hb : 0 < b) :
    b ^ (-(3 / 2 : ℝ)) * (√π / 2) = √(π / b) / (2 * b) := by
  have hs : 0 < √b := Real.sqrt_pos.mpr hb
  have h32 : b ^ (3 / 2 : ℝ) = b * √b := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [Real.rpow_neg hb.le, h32, Real.sqrt_div' _ hb.le]
  field_simp

lemma tns_e0_int {b : ℝ} (hb : 0 < b) : Integrable (tns_e0 b) := integrable_exp_neg_mul_sq hb

lemma tns_e1_int {b : ℝ} (hb : 0 < b) : Integrable (tns_e1 b) := integrable_mul_exp_neg_mul_sq hb

lemma tns_e2_int {b : ℝ} (hb : 0 < b) : Integrable (tns_e2 b) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  show Integrable (fun t : ℝ => t ^ 2 * exp (-b * t ^ 2))
  simpa [Real.rpow_two] using this

lemma tns_e0_val {b : ℝ} (hb : 0 < b) : ∫ t, tns_e0 b t = √(π / b) := integral_gaussian b

lemma tns_e1_val (b : ℝ) : ∫ t, tns_e1 b t = 0 := tns_odd_line

lemma tns_e2_val {b : ℝ} (hb : 0 < b) : ∫ t, tns_e2 b t = √(π / b) / (2 * b) := by
  have h := tns_sq_line hb
  show ∫ t : ℝ, t ^ 2 * exp (-b * t ^ 2) = _
  rw [h, tns_sqrt_div_eq hb]

lemma tns_norm_exp (b : ℝ) (x : Fin 3 → ℝ) :
    exp (-(b * ‖WithLp.toLp 2 x‖ ^ 2)) = tns_E3 b x := by
  rw [tns_t2]
  simp only [tns_E3, tns_e0, PiLp.toLp_apply]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1; ring

end RieszChaos.ProofsB
