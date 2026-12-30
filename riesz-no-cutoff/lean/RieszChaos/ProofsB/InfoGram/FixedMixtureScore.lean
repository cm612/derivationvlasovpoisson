module

public import RieszChaos.ProofsB.InfoGram.Mixture
public import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # The original-N mixture parameter score is a scalar weight times the pure score -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem infoGram_fixed_mixture_score {ell : ℕ} (f : ParameterSpace ell→Phase→ℝ)
    (W : Phase→ℝ) (δ a : ℝ) (η : ParameterSpace ell) (z : Phase)
    (huniq : UniqueDiffWithinAt ℝ (doubledParameterBox a ell) η)
    (hf : 0 < f η z) (hq : 0 < (1-δ)*f η z+δ*W z)
    (D : ParameterSpace ell →L[ℝ] ℝ)
    (hD : HasFDerivWithinAt (fun ξ=>f ξ z) D (doubledParameterBox a ell) η) :
    let q (ξ : ParameterSpace ell) (z : Phase) := (1-δ)*f ξ z+δ*W z
    ∀ i,fisherScore q a η z i=((1-δ)*f η z/q η z)*fisherScore f a η z i := by
  intro q i
  have hQ : HasFDerivWithinAt (fun ξ=>q ξ z) ((1-δ) • D) (doubledParameterBox a ell) η :=
    (hD.const_mul (1-δ)).add_const (δ*W z)
  unfold fisherScore
  rw [(hQ.log hq.ne').fderivWithin huniq,(hD.log hf.ne').fderivWithin huniq]
  change (q η z)⁻¹*((1-δ)*D (EuclideanSpace.single i (1:ℝ))) =
    ((1-δ)*f η z/q η z)*((f η z)⁻¹*D (EuclideanSpace.single i (1:ℝ)))
  have hqn : q η z≠0 := hq.ne'
  field_simp [hf.ne',hqn]

end RieszChaos.ProofsB
