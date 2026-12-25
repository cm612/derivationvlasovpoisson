module

public import RieszChaos.Main.ProcessData

/-!
# Definition-only file for the adjoint-representative closing term

The structure `AdjointRepresentative` is copied verbatim from the statement
file `RieszChaos/Main/TheoremProcess.lean` so that proof modules can import
the definition without importing the statement file.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos

/-- A jointly continuous bounded representative of `U_t^* φ_t` for every
`t ∈ [0,T]`. -/
structure AdjointRepresentative {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (φ : ProcessTest f T) where
  ψ : ℝ → Phase → ℝ
  continuousOn : ContinuousOn (Function.uncurry ψ)
    ((processTimeInterval T) ×ˢ (Set.univ : Set Phase))
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    |ψ t z| ≤ C
  ae_eq : ∀ t ∈ processTimeInterval T,
    ψ t =ᵐ[vlasovMeasure f 0] adjointTestClass D φ t

end RieszChaos
