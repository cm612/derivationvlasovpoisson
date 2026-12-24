module

public import RieszChaos.Infra.TraceLog

/-!
# Existence of spectral resolutions for positive Hilbert–Schmidt operators

Abstract wrapper around `exists_hasSpectralResolution` (TraceLog): a self-adjoint
Hilbert–Schmidt operator `A` on a real Hilbert space with
`⟪x,x⟫ + ⟪A x,x⟫ > 0` for `x ≠ 0` admits a `HasSpectralResolution A`.
The compact spectral theorem is used inside TraceLog.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace

namespace RieszChaos

universe u

/-- Spectral resolution of a positive self-adjoint Hilbert–Schmidt operator, stated with the
quadratic-form hypothesis `⟪x,x⟫ + ⟪A x,x⟫ > 0` (equivalently `I + A` strictly positive). -/
theorem exists_spectralResolution_of_quadratic_pos {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (hA : IsHilbertSchmidt A) (hsa : IsSelfAdjoint A)
    (hpos : ∀ x : E, x ≠ 0 → 0 < ⟪x, x⟫_ℝ + ⟪A x, x⟫_ℝ) :
    Nonempty (HasSpectralResolution A) := by
  refine exists_hasSpectralResolution A hA hsa ?_
  intro x hx
  have h := hpos x hx
  simpa [inner_add_left] using h

end RieszChaos

end
