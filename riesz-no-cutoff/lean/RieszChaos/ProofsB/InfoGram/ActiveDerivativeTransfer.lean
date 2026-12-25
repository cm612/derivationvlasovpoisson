module

public import RieszChaos.ProofsB.InfoGram.ActiveFisherIntegrable

/-! # Local constructed parameter derivatives transfer to the canonical profiles -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Equality on the actual doubled box transfers every derivative
used by the posterior lemma, including its faces. No comparison of
the two analytic extensions outside that box is needed. -/
theorem infoGram_active_derivative_transfer {ell m : ℕ} {a C : ℝ}
    (g f : ParameterSpace ell→Phase→ℝ)
    (he : ∀ η∈doubledParameterBox a ell,g η=f η)
    (h : paramLogDerivativeBound f a m C) :
    paramLogDerivativeBound g a m C ∧
      ∀ η∈doubledParameterBox a ell,∀ z i,fisherScore g a η z i=fisherScore f a η z i := by
  have hlog (z : Phase) : EqOn (fun η=>Real.log (g η z))
      (fun η=>Real.log (f η z)) (doubledParameterBox a ell) :=
    fun η hη=>congrArg (fun q : Phase→ℝ=>Real.log (q z)) (he η hη)
  refine ⟨⟨fun z=>(h.1 z).congr (hlog z),?_⟩,?_⟩
  · intro j hj₀ hj₁ indices η hη z
    unfold paramPartialDeriv
    rw [iteratedFDerivWithin_congr (hlog z) hη]
    exact h.2 j hj₀ hj₁ indices η hη z
  · intro η hη z i
    unfold fisherScore
    rw [fderivWithin_congr' (hlog z) hη]

end RieszChaos.ProofsB
