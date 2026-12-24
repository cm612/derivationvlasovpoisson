module
public import ThermalChaos.Infra.Torus.Bounds
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! One-dimensional substitutions for the three-dimensional Newton shell
calculation, avoiding any unproved spherical average identity. -/
@[expose] public section
namespace ThermalChaos.GreenProofs
open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem gd_square_image_Ioi (z : ℝ) (hz : 0 ≤ z) :
    (fun t : ℝ => t^2) '' Ioi z = Ioi (z^2) := by
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact pow_lt_pow_left₀ (show z < t from ht) hz (by decide)
  · intro hu
    have hu' : z^2 < u := hu
    have hu0 : 0 ≤ u := (sq_nonneg z).trans hu'.le
    refine ⟨Real.sqrt u,?_,Real.sq_sqrt hu0⟩
    exact (Real.lt_sqrt hz).2 hu'

theorem gd_shift_square_image (z : ℝ) :
    (fun t : ℝ => z^2+t^2) '' Ioi 0 = Ioi (z^2) := by
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    change z^2 < z^2+t^2
    have h : 0 < t := ht
    nlinarith [sq_pos_of_pos h]
  · intro hu
    have h : 0 < u-z^2 := sub_pos.mpr hu
    refine ⟨Real.sqrt (u-z^2),Real.sqrt_pos.mpr h,?_⟩
    change z^2+(Real.sqrt (u-z^2))^2 = u
    rw [Real.sq_sqrt h.le]
    ring

/-- Cylindrical radial substitution. The substitution theorem is valid for
arbitrary real functions (including the Bochner-integral junk case). -/
theorem gd_cylindrical_radial_change (z : ℝ) (h : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), t*h (Real.sqrt (z^2+t^2))) =
      ∫ s in Ioi |z|, s*h s := by
  let f := fun t : ℝ => h (Real.sqrt t)
  have d₁ (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun t => z^2+t^2) (2*t) (Ioi 0) t := by
    convert (((hasDerivAt_const t (z^2)).add ((hasDerivAt_id t).pow 2)).hasDerivWithinAt (s := Ioi (0:ℝ))) using 1
    · funext y
      rfl
    · simp [id_eq]
  have d₂ (t : ℝ) (ht : t ∈ Ioi |z|) :
      HasDerivWithinAt (fun t => t^2) (2*t) (Ioi |z|) t := by
    convert (((hasDerivAt_id t).pow 2).hasDerivWithinAt (s := Ioi |z|)) using 1
    · funext y
      rfl
    · simp [id_eq]
  have hi₁ : InjOn (fun t : ℝ => z^2+t^2) (Ioi 0) := by
    intro t ht u hu htu
    have h₀ : 0 < t := ht
    have h₁ : 0 < u := hu
    have he : t^2 = u^2 := by linarith
    rcases lt_trichotomy t u with h'|h'|h'
    · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ h' h₀.le (by decide : 2 ≠ 0))) he)
    · exact h'
    · exact False.elim ((ne_of_gt (pow_lt_pow_left₀ h' h₁.le (by decide : 2 ≠ 0))) he)
  have hi₂ : InjOn (fun t : ℝ => t^2) (Ioi |z|) := by
    intro t ht u hu htu
    have h₀ : 0 < t := (abs_nonneg z).trans_lt ht
    have h₁ : 0 < u := (abs_nonneg z).trans_lt hu
    rcases lt_trichotomy t u with h'|h'|h'
    · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ h' h₀.le (by decide : 2 ≠ 0))) htu)
    · exact h'
    · exact False.elim ((ne_of_gt (pow_lt_pow_left₀ h' h₁.le (by decide : 2 ≠ 0))) htu)
  have e₁ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d₁ hi₁ f
  have e₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d₂ hi₂ f
  rw [gd_shift_square_image] at e₁
  rw [gd_square_image_Ioi _ (abs_nonneg z),sq_abs] at e₂
  have l₁ : (∫ t in Ioi (0:ℝ), |2*t| • f (z^2+t^2)) =
      2*(∫ t in Ioi (0:ℝ), t*h (Real.sqrt (z^2+t^2))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change |2*t| * f (z^2+t^2) = 2*(t*h (Real.sqrt (z^2+t^2)))
    rw [abs_of_nonneg (by have : 0 < t := ht; positivity)]
    unfold f
    ring
  have l₂ : (∫ t in Ioi |z|, |2*t| • f (t^2)) = 2*(∫ t in Ioi |z|, t*h t) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := ((abs_nonneg z).trans_lt ht).le
    change |2*t| * f (t^2) = 2*(t*h t)
    rw [abs_of_nonneg (by positivity)]
    unfold f
    rw [Real.sqrt_sq ht0]
    ring
  rw [l₁] at e₁
  rw [l₂] at e₂
  linarith

theorem gd_vertical_integral (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (∫ z in Ioo (-s) s, (Real.sqrt (r^2+s^2-2*r*z))⁻¹) =
      ((r+s)-|r-s|)/r := by
  have hA (z : ℝ) (hz : z ∈ Ioo (-s) s) : 0 ≤ r^2+s^2-2*r*z := by
    have hz' : z < s := hz.2
    nlinarith [mul_pos hr (sub_pos.mpr hz'),sq_nonneg (r-s)]
  have hEq : (∫ z in Ioo (-s) s, (Real.sqrt (r^2+s^2-2*r*z))⁻¹) =
      ∫ z in Ioo (-s) s, (r^2+s^2-(2*r)*z)^(-(1/2:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    change (Real.sqrt (r^2+s^2-2*r*z))⁻¹ = (r^2+s^2-2*r*z)^(-(1/2:ℝ))
    rw [Real.sqrt_eq_rpow,Real.rpow_neg (hA z hz)]
  rw [hEq,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by linarith)]
  rw [intervalIntegral.integral_comp_sub_mul (fun t : ℝ => t^(-(1/2:ℝ)))
    (show 2*r ≠ 0 by positivity) (r^2+s^2)]
  rw [show r^2+s^2-2*r*s = (r-s)^2 by ring,show r^2+s^2-2*r*(-s) = (r+s)^2 by ring]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
    abs_of_pos (add_pos hr hs)]
  field_simp
  <;> ring

end ThermalChaos.GreenProofs
