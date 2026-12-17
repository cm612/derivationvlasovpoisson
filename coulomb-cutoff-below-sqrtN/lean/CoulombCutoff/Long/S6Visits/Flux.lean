module

public import CoulombCutoff.Long.S2Law.ReferenceDensity
public import CoulombCutoff.Short.S5Consequences.CountLimit

/-!
# Finiteness of the flux (rev3 `eq:flux`)

Realises `eq:flux` of rev3 §6.1 (L2030-2038; node B.6.1, R3.6.1):
`∫_0^T ∫_{ℝ⁹} |v - v'| W_t(x,v) W_t(x,v') dx dv dv' dt < +∞`, `W_t = W ∘ φ_{0,t}`
(`transportedWeight`), for a datum `(W, n, f_in)` of `eq:data` and the classical solution `f` with
its characteristics `φ`; "this explains why we need no first moment".

Lean form: the integral is a lower integral in `ℝ≥0∞` and the statement is `< ⊤`
(`flux_finite`), so that finiteness is not hidden by a Bochner junk value. The integration over
`ℝ⁹` is over `Pos × Pos × Pos` with `q = (x, v, v')`, as in `collisionRate` (A.S5.8).

Additional claim (not printed): `collisionRate` (the main term `𝒜(I)` of `eq:visitlaw`) is a
Bochner integral, hence `0` if the integrand is not integrable. Since `f_t ≤ C W_t` the integrand
with `f` is integrable on `[0,T] × ℝ⁹` (Q39); `collisionIntegrand_integrable` states this, so
that `collisionRate f I` is not a junk value (needed by `VisitsStatement`).

Differs from the paper: the paper takes `W_t` as given by `eq:weight`; here `φ` is any family of
characteristics (unique, A.I4.1) and the constant depends on `ω, T` and the datum only.

Main declarations: `flux_finite`, `collisionIntegrand_integrable`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:flux`** (rev3 L2030-2038, R3.6.1; B.6.1): `∫_0^T ∫ |v - v'| W_t(x,v) W_t(x,v') < ∞`. -/
theorem flux_finite :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
        ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
          ENNReal.ofReal (‖q.2.1 - q.2.2‖ * transportedWeight W φ t (q.1, q.2.1) *
            transportedWeight W φ t (q.1, q.2.2)) < ⊤ := by
  sorry

/-- The integrand of `collisionRate` (the main term of `eq:visitlaw`) is integrable on
`[0,T] × ℝ⁹` (rev3 R3.6.1 with `f_t ≲ W_t`, Q39; B.6.1), so `collisionRate f I` for `I ⊆ [0,T]` is
not a Bochner junk value. -/
theorem collisionIntegrand_integrable :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
        Integrable (fun p : ℝ × (Pos × Pos × Pos) =>
          ‖p.2.2.1 - p.2.2.2‖ * f p.1 (p.2.1, p.2.2.1) * f p.1 (p.2.1, p.2.2.2))
          ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume) := by
  sorry

end CoulombCutoff
