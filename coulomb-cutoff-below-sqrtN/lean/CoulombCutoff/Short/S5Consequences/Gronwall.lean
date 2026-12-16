module

public import CoulombCutoff.Short.S2Log.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Gronwall for the trajectories (rev4 Remark 5, third step)

Realises the Gronwall step of Remark 5 (rev4 L760-764, R4.5.1; node A.S5.4): "Gronwall applied to
the characteristic equations with Lipschitz field `E_t`", the deterministic inequality
`sup_{t ≤ T} |Z_i(t) - Z̄_i(t)|² ≲_T ∫_0^T |ΔF_i(t)|² dt`, pathwise, with `Z̄_i(t) = φ_{t,0}(Z_i(0))`.

Proof route: `u = X - X̄`, `w = V - V̄` satisfy `u̇ = w`, `ẇ = ΔF_i + (E_t(X) - E_t(X̄))`
(from `IsParticleFlow` and `IsVlasovCharacteristic`), so `g = |u|² + |w|²` has
`ġ ≤ (3 + L) g + |ΔF_i|²`, `g(0) = 0`, hence `g(t) ≤ e^{(3+L)T} ∫_0^T |ΔF_i|²` (Mathlib
`gronwallBound`, or the integrated form).
Differs from the paper: `|Z|²` is `phaseDist²` (equivalent up to a factor 2); the integral and
the supremum are `ENNReal`-valued (`lintegral`, `⨆`), so that no integrability or boundedness is
claimed; the Lipschitz constant `L` of `E_t` on `[0, T]` is an explicit hypothesis (it is
`C` of `eq:bounds`, A.S2.1).

Main declarations: `sup_Z_sub_barZ_sq_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Remark 5, step (3): Gronwall** (A.S5.4). If `E_s` is `L`-Lipschitz for `s ∈ [0, T]`, there
is `C` depending only on `L, T` such that for every sign `ω`, solution `f`, characteristic `φ`
of `f`, `N`, particle flow `Φ`, configuration `Z₀` and label `i`,
`sup_{t ≤ T} d(Z_i(t), φ_{t,0} Z_i(0))² ≤ C ∫_0^T |ΔF_i(t)|² dt`. -/
theorem sup_Z_sub_barZ_sq_le (L T : ℝ) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsVlasovCharacteristic ω f φ →
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x y, ‖selfField ω f s x - selfField ω f s y‖ ≤ L * ‖x - y‖) →
      ∀ (N : ℕ) (Φ : ℝ → Config N → Config N),
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        ∀ (Z₀ : Config N) (i : Fin N),
          ⨆ t ∈ Set.Icc (0 : ℝ) T,
              ENNReal.ofReal (phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ^ 2) ≤
            ENNReal.ofReal C *
              ∫⁻ t in Set.Icc (0 : ℝ) T,
                ENNReal.ofReal (‖forceDefect ω f t (Φ t Z₀) i‖ ^ 2) := by
  sorry

end CoulombCutoff
