module

public import RieszChaos.ProofsB.M3.DriftEnvelope

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- Conditional drift input from the short-time shell jets. -/
def mthree_drift_pointwise (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) : Prop :=
  ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ t₀ → s ∈ Icc (0 : ℝ) T →
    let p := micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1, v) j) i.2
    let D (i j : Phase) := fderiv ℝ (fun v : Pos => g (i.1, v) j) i.2
    (∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x, v) j)) ∧
    Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
    (∀ x j, ContDiff ℝ 1 (fun v : Pos => g (x, v) j)) ∧ Measurable (Function.uncurry D) ∧
    (∃ P Q B : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B ∧ (∀ i j, ‖p i j‖ ≤ P) ∧
      (∀ i j, ‖g i j‖ ≤ Q) ∧ ∀ i j, ‖D i j‖ ≤ B) ∧
    (∀ i j, ‖g i j‖ ≤ mthree_drift_envelope α C r h Φ s i j) ∧
    (∀ i j, ‖D i j‖ ≤ (2 * (h / r)) *
      (h⁻¹ * (∫ u in (0 : ℝ)..h, varSupGradBound α C r Φ s i j u)) +
        varSupGradBound α C r Φ s i j 0)

end RieszChaos.ProofsB
