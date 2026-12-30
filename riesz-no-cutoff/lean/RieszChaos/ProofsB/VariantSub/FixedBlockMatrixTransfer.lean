module

public import RieszChaos.ProofsB.Dense.CanonicalMixtureBudget
public import RieszChaos.Proofs.GaussianHS

/-! # Finite-block Fisher separation under entrywise perturbations -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Matrix RieszChaos.Proofs
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem variant_fixed_block_matrix_transfer {ell N : ℕ} (hN : 0<N)
    (P Q : ParameterizedLaw ell) (a t c C G δ : ℝ) (hc : 0<c) (hG : 0≤G) (hδ : 0≤δ)
    (h0 : P.f0=Q.f0)
    (hSpec : FisherSpectralBounds P a N t c C)
    (hGain : ∀ η∈doubledParameterBox a ell,G ≤ posteriorPositivePartHSSq P a N N t η)
    (hBudget : (ell:ℝ)^2*δ^2 ≤ min ((c/2)^2) (G/4))
    (hEntry : ∀ η∈doubledParameterBox a ell,∀ i j,
      |fisherTime Q a N t η i j-fisherTime P a N t η i j| ≤ δ) :
    FisherSpectralBounds Q a N t (c/2) (C+c/2) ∧
      ∀ η∈doubledParameterBox a ell,G/4 ≤ posteriorFullHSSq Q a N t η := by
  have hHS (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      matrixHSSq (fisherTime Q a N t η-fisherTime P a N t η) ≤ min ((c/2)^2) (G/4) := by
    refine le_trans ?_ hBudget
    unfold matrixHSSq
    calc
      _ ≤ ∑ i : Fin ell,∑ j : Fin ell,δ^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa only [Matrix.sub_apply,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hEntry η hη i j) 2
      _ = _ := by simp; ring
  obtain ⟨hs,hpos⟩ := dense_canonical_mixture_budget le_rfl hN P Q a t c C G hc hG h0 hSpec hGain hHS
  refine ⟨hs,fun η hη=>(hpos η hη).trans ?_⟩
  have hNN : posteriorP N N=1 := div_self (by exact_mod_cast hN.ne')
  let X := fisherTime Q a N t η-fisherInitial Q a η
  have hX : IsSelfAdjoint X := by
    have h := RieszChaos.Proofs.dense_fisher_difference_selfAdjoint Q a t η (N:=N) (k:=N)
    simpa only [posteriorMatrixDifference,hNN,one_smul] using h
  let U := matrixPositivePart X
  let V := X⁻
  have hU : U.PosSemidef := (CFC.posPart_nonneg X).posSemidef
  have hV : V.PosSemidef := (CFC.negPart_nonneg X).posSemidef
  have hUV : U*V=0 := CFC.posPart_mul_negPart X
  have hVU : V*U=0 := CFC.negPart_mul_posPart X
  have hZ : X=U-V := (CFC.posPart_sub_negPart X hX).symm
  have hsplit : matrixHSSq X=matrixHSSq U+matrixHSSq V := by
    have hXH : X.IsHermitian := hX
    rw [hsSq_eq_trace,hXH,hsSq_eq_trace,hU.isHermitian,hsSq_eq_trace,hV.isHermitian]
    conv_lhs => rw [hZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hUV,hVU,sub_zero,zero_sub,sub_neg_eq_add]
    exact Matrix.trace_add _ _
  have h : matrixHSSq U ≤ matrixHSSq X := by rw [hsplit]; exact le_add_of_nonneg_right (matrixHSSq_nonneg _)
  simpa only [posteriorPositivePartHSSq,posteriorFullHSSq,posteriorMatrixDifference,
    hNN,one_smul,X,U] using h

end RieszChaos.ProofsB
