module

public import RieszChaos.ProofsB.VarConc.VarConcK4e
public import RieszChaos.Main.TheoremOverlap

/-! # Concentration criterion (the final discharge of the overlap hypothesis) -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace RieszChaos

/-- Concentration of the empirical means under the particle law, uniformly in time. -/
theorem concentration_criterion {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (hc : ConcCondition T f S) :
    ∀ φ : Phase →ᵇ ℝ, ‖φ‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, (particleLaw (S N) (f 0) t).real
        {Z | δ < |concMean φ Z - ∫ z, φ z ∂vlasovMeasure f t|} ≤ ε :=
  ProofsB.conc_criterion_of_overlap hf (theorem_overlap hf) S hS hc

end RieszChaos
