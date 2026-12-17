module

public import CoulombCutoff.Short.S4Average.AssemblyDefs

/-!
# Assembly, clause 2: `P` along the particle flow

Realises "The derivatives are understood almost everywhere. The core is Lipschitz, and translation
of the integrals along characteristics gives local Lipschitz continuity also in time. ... The flow
preserves volume, so these identities hold along almost every trajectory for almost every time"
(rev4 L739-746; node A.S4.23b, second clause of `averaging_core`): along a.e. trajectory of the
particle flow, `P(t) - P(s) = ∫_s^t Q`. Route: `eq:translation` (`DN_primitive_eq`, Translation),
the derivative of the weights along the flow (WeightDeriv: `rowH_flow_hasDerivAt`), absolute
continuity of a product of Lipschitz functions of time, volume preservation of the flow (A.I2.2)
for the a.e. statement.

Main declaration: `Pfixed_flow_identity`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Clause 2 of Proposition 3** (A.S4.23b): along almost every trajectory of the particle flow,
`Pfixed` is the integral of `Qfixed`. -/
theorem Pfixed_flow_identity :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₁ : ℕ, ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
      ∀ N : ℕ, N₁ ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T,
            IntervalIntegrable (fun r => c.Qfixed N r (Φ r Z₀)) volume s t ∧
            c.Pfixed N t (Φ t Z₀) - c.Pfixed N s (Φ s Z₀) =
              ∫ r in s..t, c.Qfixed N r (Φ r Z₀) := by
  sorry

end CoulombCutoff
