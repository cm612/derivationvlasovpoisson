module

public import CoulombCutoff.Short.S4Average.AssemblyDefs
public import CoulombCutoff.Short.S4Average.AssemblyFlowAux

/-!
# Assembly, clause 2: `P` along the particle flow

Realises "The derivatives are understood almost everywhere. The core is Lipschitz, and translation
of the integrals along characteristics gives local Lipschitz continuity also in time. ... The flow
preserves volume, so these identities hold along almost every trajectory for almost every time"
(rev4 L739-746; node A.S4.23b, second clause of `averaging_core`): along a.e. trajectory of the
particle flow, `P(t) - P(s) = ∫_s^t Q`. Route: `eq:translation` (`DN_primitive_eq`, Translation),
the derivative of the weights along the flow (WeightDeriv: `rowH_flow_hasDerivAt`), absolute
continuity of a product of Lipschitz functions of time, volume preservation of the flow (A.I2.2)
for the a.e. statement.  Lean route (helpers in `AssemblyFlowAux`): `N₁` is chosen with `N₁ ≥ 2`
and `τ ≤ 1/2` (so `m ≤ τ ≤ 1/2`); for a.e. `Z₀` the derivative of `t ↦ P(t, Φ_t Z₀)` is `Q` for
a.e. `t ∈ (0, T)` (`AvgCtx.ae_traj_hasDerivAt_Pfixed`), the map is absolutely continuous on
`[0, T]` (`AvgCtx.Pfixed_traj_absolutelyContinuous`), and the fundamental theorem of calculus for
absolutely continuous functions (`ftc_of_absolutelyContinuous_ae`) gives the identity.
Differs from the paper: none in substance (`𝔇_N(w_i w_j)` is the Fréchet derivative `DNop`, which
is the derivative along the flow wherever the weights are differentiable, i.e. a.e. by
Rademacher).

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
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₀, hN₀⟩ := tauScale_eventually_le (1 / 2) (by norm_num)
  refine ⟨max N₀ 2, fun c hc N hN Φ hΦ => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hτ : tauScale N ≤ 1 / 2 := hN₀ N (le_trans (le_max_left _ _) hN)
  filter_upwards [c.ae_traj_hasDerivAt_Pfixed hχ hω hT hc hN2 hτ hΦ] with Z₀ hZ₀
  intro s hs t ht
  have hac := c.Pfixed_traj_absolutelyContinuous hχ hω hT hc hN2 hτ hΦ Z₀
  have hst : s ≤ t := ht.1
  refine ftc_of_absolutelyContinuous_ae hst (hac.mono ?_) ?_
  · rw [Set.uIcc_of_le hst, Set.uIcc_of_le hT.le]
    exact Set.Icc_subset_Icc hs.1 ht.2
  · filter_upwards [hZ₀] with r hr hrst
    exact hr ⟨lt_of_le_of_lt hs.1 hrst.1, lt_of_lt_of_le hrst.2 ht.2⟩

end CoulombCutoff
