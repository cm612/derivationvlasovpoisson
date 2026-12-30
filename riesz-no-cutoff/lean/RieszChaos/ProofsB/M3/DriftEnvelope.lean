module

public import RieszChaos.ProofsB.M3.DriftZero

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

noncomputable def mthree_drift_envelope (α C r h : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) : ℝ :=
  h⁻¹ * (∫ u in (0 : ℝ)..h, varSupGradBound α C r Φ s x y u) +
    varSupGradBound α C r Φ s x y 0

theorem mthree_drift_envelope_symm (α C r h : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) :
    mthree_drift_envelope α C r h Φ s x y = mthree_drift_envelope α C r h Φ s y x := by
  unfold mthree_drift_envelope
  rw [show (fun u => varSupGradBound α C r Φ s x y u) =
    (fun u => varSupGradBound α C r Φ s y x u) from funext (mthree_grad_bound_symm α C r Φ s x y)]
  rw [mthree_grad_bound_symm α C r Φ s x y 0]

theorem mthree_drift_zero_measurable {α T C r s : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    (hs : s ∈ profileTimeInterval T) (x : Phase) :
    Measurable (fun y => varSupGradBound α C r Φ s x y 0) := by
  let E : Set Phase := {y | ‖position (Φ s s x) - position (Φ s s y)‖ ≤ 2 * r}
  have hm : MeasurableSet E :=
    (continuous_const.sub (continuous_fst.comp (flow_two_time_continuous hΦ hs hs))).norm.measurable
      measurableSet_Iic
  have hi : Measurable (E.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hm
  simpa only [varSupGradBound, add_zero, E] using
    ((hi.const_mul (r ^ (-1 - α))).add_const (r ^ (2 - α))).const_mul (C * r)

theorem mthree_drift_time_nonneg {α C r h s : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hh : 0 ≤ h) (Φ : ℝ → ℝ → Phase → Phase) (x y : Phase) :
    0 ≤ ∫ u in (0 : ℝ)..h, varSupGradBound α C r Φ s x y u :=
  intervalIntegral.integral_nonneg hh fun _u hu => varSup_grad_nonneg hC hr Φ s x y hu.1

theorem mthree_drift_envelope_nonneg {α C r h s : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hh : 0 ≤ h) (Φ : ℝ → ℝ → Phase → Phase) (x y : Phase) :
    0 ≤ mthree_drift_envelope α C r h Φ s x y :=
  add_nonneg (mul_nonneg (inv_nonneg.mpr hh) (mthree_drift_time_nonneg hC hr hh Φ x y))
    (varSup_grad_nonneg hC hr Φ s x y le_rfl)

/-- A common majorant for the second derivative, with the factor from the time term. -/
theorem mthree_drift_second_le {α C r h s : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hrh : r ≤ h) (Φ : ℝ → ℝ → Phase → Phase) (x y : Phase) :
    (2 * (h / r)) * (h⁻¹ * (∫ u in (0 : ℝ)..h, varSupGradBound α C r Φ s x y u)) +
      varSupGradBound α C r Φ s x y 0 ≤
    (2 * (h / r)) * mthree_drift_envelope α C r h Φ s x y := by
  unfold mthree_drift_envelope
  rw [mul_add]
  apply add_le_add_right
  have hfactor : 1 ≤ 2 * (h / r) := by
    have hdiv : 1 ≤ h / r := (one_le_div hr).2 hrh
    linarith
  exact le_mul_of_one_le_left (varSup_grad_nonneg hC hr Φ s x y le_rfl) hfactor

theorem mthree_drift_lintegral_scale {μ : Measure Phase} {F : Phase → ℝ} {a B : ℝ}
    (ha : 0 ≤ a) (hF : (∫⁻ y, ENNReal.ofReal (F y) ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ y, ENNReal.ofReal (a * F y) ∂μ) ≤ ENNReal.ofReal (a * B) := by
  simp_rw [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr

theorem mthree_drift_lintegral_add {μ : Measure Phase} {F G : Phase → ℝ} {A B : ℝ}
    (hF : ∀ y, 0 ≤ F y) (hG : ∀ y, 0 ≤ G y) (hGm : Measurable G)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : (∫⁻ y, ENNReal.ofReal (F y) ∂μ) ≤ ENNReal.ofReal A)
    (h2 : (∫⁻ y, ENNReal.ofReal (G y) ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ y, ENNReal.ofReal (F y + G y) ∂μ) ≤ ENNReal.ofReal (A + B) := by
  simp_rw [fun y => ENNReal.ofReal_add (hF y) (hG y)]
  rw [lintegral_add_right _ hGm.ennreal_ofReal, ENNReal.ofReal_add hA hB]
  exact add_le_add h1 h2

end RieszChaos.ProofsB
