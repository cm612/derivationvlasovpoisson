module

public import CoulombCutoff.Setting.Kernel

/-!
# Cutoff kernels

Realises the class of cutoff kernels of rev3 (`eq:core`) and the kernel
`K_ε(x) = ω x / max(|x|, ε)³` of rev4 §2, nodes A.Set.4, A.Set.5, A.Set.6.
Lean form: the Lipschitz condition is the pointwise inequality with constant `C₀ ε⁻³`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The class of cutoff kernels (rev3 `eq:core`; A.Set.4): odd, equal to `K` outside `B_ε`,
and Lipschitz with constant `C₀ ε⁻³`. -/
structure IsCutoffKernel (ω ε C₀ : ℝ) (Kε : Pos → Pos) : Prop where
  /-- `Kε` is odd. -/
  odd : ∀ x, Kε (-x) = -Kε x
  /-- `Kε = K` outside the ball of radius `ε`. -/
  eq_outside : ∀ x, ε ≤ ‖x‖ → Kε x = coulombKernel ω x
  /-- `Kε` is Lipschitz with constant `C₀ ε⁻³`. -/
  lipschitz : ∀ x y, ‖Kε x - Kε y‖ ≤ C₀ * (ε ^ 3)⁻¹ * ‖x - y‖

/-- The cutoff kernel `K_ε(x) = ω x / max(|x|, ε)³` of rev4 §2 (A.Set.5). -/
noncomputable def maxCutoffKernel (ω ε : ℝ) (x : Pos) : Pos := (ω * (max ‖x‖ ε ^ 3)⁻¹) • x

/-- rev4 §2: `K_ε` belongs to the class of rev3 `eq:core`, with a universal constant (A.Set.6). -/
theorem maxCutoffKernel_isCutoffKernel :
    ∃ C₀ : ℝ, ∀ ω ∈ ({1, -1} : Set ℝ), ∀ ε > 0, IsCutoffKernel ω ε C₀ (maxCutoffKernel ω ε) := by
  sorry

end CoulombCutoff
