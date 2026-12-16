module

public import CoulombCutoff.Short.S2Log.Bounds

/-!
# Centring of the score (R4.2.3)

Realises the unnumbered claim R4.2.3 of rev4 §2.1 (node A.S2.4): for `ψ_t = ∇_v log f_t` and an
odd force `Q`, `Π₂ h^Q_t = ψ_t(z) · (Q * ρ_t)(x)` and `Π₁ Π₂ h^Q_t = 0`, "by integration in
velocity" (`∫ f_t ∇_v log f_t dv = 0`).  Also `Π₁ h = Π₂ h` (symmetry of `h^Q` for odd `Q`),
which is what makes the expansion of `UQ` match `(1 - Π₁)(1 - Π₂)`.

Lean form: `Q` is odd, measurable and bounded (`K_ε` is); the integrability needed comes from
`VPBounds` (`f_t ≲ e^{-c'|v|}`, `|∇ log f_t| ≤ C`).  `(Q * ρ_t)(x) = ∫ ρ_t(y) Q(x - y) dy`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 R4.2.3 (A.S2.4): `Π₂ h^Q_t (z) = ψ_t(z) · (Q * ρ_t)(x)` for `ψ_t = ∇_v log f_t`. -/
theorem projSecond_hQ_score {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (hb : VPBounds ω f t c' C)
    (hc : 0 < c') {Q : Pos → Pos} (hQodd : ∀ x, Q (-x) = -Q x) (hQm : Measurable Q)
    (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) (z : Phase) :
    projSecond (vlasovMeasure f t) (hQ (score f t) Q) z =
      inner ℝ (score f t z) (∫ y, spatialDensity f t y • Q (z.1 - y)) := by
  sorry

/-- rev4 R4.2.3 (A.S2.4): `Π₁ h^Q_t = Π₂ h^Q_t` (symmetry of `h^Q` for odd `Q`). -/
theorem projFirst_hQ_eq_projSecond {ψ : Phase → Pos} {Q : Pos → Pos} (μ : Measure Phase)
    (hQodd : ∀ x, Q (-x) = -Q x) (z : Phase) :
    projFirst μ (hQ ψ Q) z = projSecond μ (hQ ψ Q) z := by
  sorry

/-- rev4 R4.2.3 (A.S2.4): `Π₁ Π₂ h^Q_t = 0` for `ψ_t = ∇_v log f_t`. -/
theorem projFirst_projSecond_hQ_score {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}
    (hb : VPBounds ω f t c' C) (hc : 0 < c') {Q : Pos → Pos} (hQodd : ∀ x, Q (-x) = -Q x)
    (hQm : Measurable Q) (hQb : ∃ CQ : ℝ, ∀ x, ‖Q x‖ ≤ CQ) :
    ∫ w, projSecond (vlasovMeasure f t) (hQ (score f t) Q) w ∂(vlasovMeasure f t) = 0 := by
  sorry

end CoulombCutoff
