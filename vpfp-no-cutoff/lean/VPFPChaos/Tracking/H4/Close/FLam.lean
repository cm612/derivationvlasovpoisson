module

public import VPFPChaos.Tracking.Interface.H4

/-!
# H4 closing: the value of the ODE `λ' = -64 λ²` at the horizon

For any `λ` solving `λ' = -64 λ²` on `[0,T]` with `λ(0) = λ₀`, one has
`λ(T) = λ₀ / (1 + 64 λ₀ T)`. This fixes the constant `lam T` of `eq:joint` and `eq:exp`
before the solution `λ` is chosen.

Main declaration: `trkH4f_lam_value`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory Set
open VPFPChaos.Tracking.Interface

/-- The value of `λ(T)` forced by the ODE `λ' = -64 λ²` with `λ(0) = λ₀`. -/
theorem trkH4f_lam_value {T lam0 : ℝ} {lam : ℝ → ℝ} (hT : 0 ≤ T)
    (hlam : trkH4_lamODE lam T) (h0 : lam 0 = lam0) :
    lam T = lam0 / (1 + 64 * lam0 * T) := by
  have hpos : ∀ s ∈ Icc (0 : ℝ) T, 0 < lam s := hlam.1
  have hlam0pos : 0 < lam0 := h0 ▸ hpos 0 ⟨le_rfl, hT⟩
  let f : ℝ → ℝ := fun s => (lam s)⁻¹ - 64 * s
  have hf : ∀ s ∈ Icc (0 : ℝ) T, HasDerivAt f 0 s := by
    intro s hs
    have h1 := (hlam.2 s hs).inv (hpos s hs).ne'
    have h2 : HasDerivAt (fun s : ℝ => 64 * s) 64 s := by
      simpa using (hasDerivAt_id s).const_mul (64 : ℝ)
    have h3 := h1.sub h2
    have hne : lam s ≠ 0 := (hpos s hs).ne'
    convert h3 using 1
    field_simp
    ring
  have hc : ∀ x ∈ Icc (0 : ℝ) T, f x = f 0 := by
    refine constant_of_has_deriv_right_zero (f := f) (a := 0) (b := T) ?_ ?_
    · intro s hs
      exact (hf s hs).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt
  have hT' := hc T ⟨hT, le_rfl⟩
  simp only [f, h0] at hT'
  have hlT : 0 < lam T := hpos T ⟨hT, le_rfl⟩
  have key : lam T * ((lam0)⁻¹ + 64 * T) = 1 := by
    have : (lam T)⁻¹ = (lam0)⁻¹ + 64 * T := by linarith
    rw [← this]
    field_simp
  rw [eq_div_iff (by positivity)]
  field_simp at key
  linarith

end VPFPChaos.Tracking.H4.Close
