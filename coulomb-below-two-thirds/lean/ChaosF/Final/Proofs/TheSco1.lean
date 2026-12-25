module

public import ChaosF.Final.Proofs.TheSetup
public import ChaosF.Final.Proofs.TheSco4

/-! # The thermal score (STEP 3, open)

`the_thermal_score`: the thermal score `score f_t - γ v` has bounded `D_z^j`, `j ≤ 3`, on the padded window.
The extra hypothesis `hg` (bounded derivatives of order `1..4` of `log g + γ|v|²/2`) holds for the thermal datum
(`the_datum_log`); for a general datum the statement is false (`γ` is unrelated to `g`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- STEP 3 (OPEN, not proved): the thermal score `score f_t - γ v` has bounded `D_z^j`, `j ≤ 3`, on the padded window.
Plan: `u = log f + γ(|v|²/2 + U)` with `U = |·|^{-1} * ρ`; `(∂_t + v·∇_x + E·∇_v) u = γ ∂_t U`; `u_0 = log g + γ|v|²/2 + γ U_0`
(bounded derivatives of order `1..4` by `hg` and the field bounds); `u_t = u_0∘φ_{0,t} + γ∫_0^t ∂_sU_s∘φ_{s,t} ds`;
`score - γ v = -∇_v u_t`. -/
theorem the_thermal_score {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    (γ : ℝ)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ B : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => Real.log (g w) + γ / 2 * ‖w.2‖ ^ 2) z‖ ≤ B) :
    ∃ C : ℝ, ∀ t ∈ paddedWindow 1 (1 / 2), ∀ (z : Phase) (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun w : Phase => score f t w - γ • w.2) z‖ ≤ C :=
  tsc_assemble hS γ hg

end ChaosF.Proofs
