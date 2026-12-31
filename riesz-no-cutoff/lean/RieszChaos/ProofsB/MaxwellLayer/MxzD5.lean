module

public import RieszChaos.ProofsB.MaxwellLayer.MxzD4

/-! # Integrability of the logarithmic correction on the time interval: the Coulomb-type
constants and the slice measurability -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- A slice of a jointly measurable function is measurable. -/
theorem mxz_slice_meas {N : ℕ} {F : ℝ → Config N → ℝ} (hF : Measurable (Function.uncurry F))
    (s : ℝ) : Measurable (F s) :=
  hF.comp (measurable_const.prodMk measurable_id)

/-- The bound of the zero-order polynomial bound of a smooth function, from the iterated derivative
of order zero. -/
theorem mxz_c_zero {c : Pos → Pos}
    (hcp : ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C * (1 + ‖x‖) ^ k) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖c x‖ ≤ C * (1 + ‖x‖) ^ k := by
  obtain ⟨k, C, hC, H⟩ := hcp 0
  exact ⟨k, C, hC, fun x => by simpa only [norm_iteratedFDeriv_zero] using H x⟩

/-- The polynomial bound of `c` and of its derivative, with one common exponent. -/
theorem mxz_c_sum {c : Pos → Pos}
    (hcp : ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n c x‖ ≤ C * (1 + ‖x‖) ^ k) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖c x‖ + ‖fderiv ℝ c x‖ ≤ C * (1 + ‖x‖) ^ k := by
  obtain ⟨k₀, C₀, hC₀, H₀⟩ := hcp 0
  obtain ⟨k₁, C₁, hC₁, H₁⟩ := hcp 1
  refine ⟨k₀ + k₁, C₀ + C₁, by linarith, fun x => ?_⟩
  have hx : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h0 : ‖c x‖ ≤ C₀ * (1 + ‖x‖) ^ (k₀ + k₁) := by
    have e := H₀ x
    rw [norm_iteratedFDeriv_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) hC₀)
  have h1 : ‖fderiv ℝ c x‖ ≤ C₁ * (1 + ‖x‖) ^ (k₀ + k₁) := by
    have e := H₁ x
    rw [norm_iteratedFDeriv_one] at e
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) hC₁)
  have h2 : 0 ≤ (1 + ‖x‖) ^ (k₀ + k₁) := by positivity
  nlinarith [h0, h1, h2]

end RieszChaos.ProofsB.Mxw
