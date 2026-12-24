module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.S6
open MeasureTheory
open scoped ENNReal

/-- Convert the finite nonnegative moment bound to the ordinary integral. -/
theorem restore_integral_of_lintegral_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (D : ℝ) (hD : 0 ≤ D)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal D) :
    (∫ x, f x ∂μ) ≤ D := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal hD]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Cancellation of the powers of the observation radius in the
one-pair conditional bound. -/
theorem restore_price_algebra (q C K L D R ρ w j B : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hR : 0 < R) (hρ : 0 < ρ) (hw : 0 < w)
    (hj : (q*ρ/R^2)*(min 1 w/w) ≤ 2*j) :
    (q*(4*C*min 1 w))*(2*(K*(2/R)^3*(L*(D*R*B))))*(56*R/w) ≤
      (7168*C*K*D)*L*(j*(R/ρ)*B) := by
  have hmul : 0 ≤ (3584*C*K*D)*L*(R/ρ)*B := by positivity
  calc
    _ = ((q*ρ/R^2)*(min 1 w/w))*((3584*C*K*D)*L*(R/ρ)*B) := by
      field_simp
      <;> ring
    _ ≤ (2*j)*((3584*C*K*D)*L*(R/ρ)*B) := mul_le_mul_of_nonneg_right hj hmul
    _ = _ := by ring

end ChaosF.S6
