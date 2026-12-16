module

public import CoulombCutoff.Short.S2Log.Bounds

/-!
# Field versus cutoff field (R4.2.5)

Realises the unnumbered claim R4.2.5 of rev4 §2.1 (node A.S2.5):
`‖E_t - K_ε * ρ_t‖_∞ ≲ ε²`, "by oddness and the Lipschitz bound on `ρ_t`" (the latter from
`eq:bounds`).

Lean form: for the bundle `VPBounds ω f t c' C` and every `ε ∈ (0, 1]`; the constant depends
only on `ω, c', C`.  The paper's consequence `N ε² ≤ 1` is `exponent`-level arithmetic with
`ε = N^{-51/100}` (A.S2.17), used in `Centred.lean`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 R4.2.5 (A.S2.5): `‖E_t(x) - (K_ε * ρ_t)(x)‖ ≤ C₀ ε²` for `ε ∈ (0,1]`. -/
theorem selfField_sub_cutoff_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ c' > 0, ∀ C : ℝ, ∃ C₀ : ℝ, ∀ (f : ℝ → Phase → ℝ) (t : ℝ),
      VPBounds ω f t c' C → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : Pos,
        ‖selfField ω f t x - ∫ y, spatialDensity f t y • maxCutoffKernel ω ε (x - y)‖ ≤
          C₀ * ε ^ 2 := by
  sorry

end CoulombCutoff
