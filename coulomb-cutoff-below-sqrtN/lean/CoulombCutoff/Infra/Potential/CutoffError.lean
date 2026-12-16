module

public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Setting.CutoffKernel

/-!
# Error of the cutoff field

Infrastructure I3, node A.I3.7 (PLAN §3). Realises rev4 R4.2.5 (`‖E - K_ε ∗ ρ‖∞ ≲ ε² ‖∇ρ‖∞`,
used in §2 with `N ε² ≤ 1`).
Lean form: for every kernel of the class `eq:core` (`IsCutoffKernel`, so in particular for
`maxCutoffKernel`), with explicit constant `(2π|ω| + (4π/5) C₀) ε²` times the Lipschitz constant of `ρ`:
`K - Kε` is odd, supported in `B_ε`, `|K| |z| = |z|⁻¹` has `∫_{B_ε} = 2π ε²`, and
`|Kε(z)| ≤ C₀ ε⁻³ |z|` gives `∫_{B_ε} |Kε| |z| ≤ (4π/5) C₀ ε²`.

Main declarations: `cutoffConv`, `norm_kernelConv_sub_cutoffConv_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The regularised field `Kε ∗ ρ (x) = ∫ ρ(y) Kε(x - y) dy` (A.I3.7). -/
noncomputable def cutoffConv (Kε : Pos → Pos) (ρ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y, ρ y • Kε (x - y)

/-- A.I3.7 (R4.2.5): `‖K∗ρ - Kε∗ρ‖∞ ≤ (2π|ω| + (4π/5) C₀) · Lip(ρ) · ε²`, for `ρ ∈ L¹ ∩ L^∞`
with `|ρ(x) - ρ(y)| ≤ L ‖x - y‖`. -/
theorem norm_kernelConv_sub_cutoffConv_le {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {ρ : Pos → ℝ} {R L : ℝ}
    (hint : Integrable ρ) (hR : ∀ x, |ρ x| ≤ R) (hL : ∀ x y, |ρ x - ρ y| ≤ L * ‖x - y‖)
    (x : Pos) :
    ‖kernelConv ω ρ x - cutoffConv Kε ρ x‖ ≤ (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₀) * L * ε ^ 2 := by
  sorry

end CoulombCutoff
