module

public import RieszChaos.ProofsB.S4.S4Defs

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- The contribution of one force summand to the scaled position and velocity. -/
noncomputable def sgePathKick (b h u : ℝ) (Q : ℝ → Pos) : Phase :=
  ((b⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, Q q,
    (h / b : ℝ) • ∫ r in (0 : ℝ)..u, Q r)

/-- The summand before time integration in a path update. -/
noncomputable def sgePathForce (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (l : ℝ) (P Q : ℝ → Phase) (v : ℝ) : Pos :=
  ((N : ℝ)⁻¹) • predictionQ α χ row N l
    (position (P v - Q v)) (velocity (P v - Q v))

end RieszChaos.ProofsB
