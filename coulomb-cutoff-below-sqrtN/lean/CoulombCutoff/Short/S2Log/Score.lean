module

public import CoulombCutoff.Short.S2Log.Bounds

/-!
# The score identity (`eq:score`)

Realises `eq:score` (rev4 (2.2), R4.2.2), node A.S2.2: `λ(0) = 0` and
`λ̇ = -∑_i ψ_t(z_i) · ΔF_i`, `ψ_t = ∇_v log f_t`, along every trajectory of the particle flow.

Lean form: the derivative is that of `s ↦ logRatio Φ f fin s Z₀` at `t ∈ [0,T]`, with
`Z = Φ t Z₀`; the hypotheses are the classical solution bounds on `[-1, T+1]` (`VPBounds`) and
the flow predicate.  The paper's argument (one line) uses that `F_N` is constant along the
flow (Liouville, A.I2.6) and `eq:vp`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 `eq:score` (R4.2.2; A.S2.2): `λ(0) = 0` and
`d/dt λ(t) = -∑_i ψ_t(z_i(t)) · ΔF_i(Z(t))` for `t ∈ [0, T]`, where `Z(t) = Φ t Z₀`. -/
theorem logRatio_deriv {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T c M B c' C : ℝ} (hT : 0 < T)
    {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), VPBounds ω f t c' C)
    {N : ℕ} (hN : 2 ≤ N) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (Z₀ : Config N) :
    logRatio Φ f fin 0 Z₀ = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => logRatio Φ f fin s Z₀)
          (-∑ i, inner ℝ (score f t ((Φ t Z₀) i)) (forceDefect ω f t (Φ t Z₀) i)) t := by
  sorry

end CoulombCutoff
