module

public import RieszChaos.ProofsB.Dense.RetainedMatrixParts
public import RieszChaos.ProofsB.Dense.ProjectionLoss
public import RieszChaos.ProofsB.InfoGram.ShortEncounterCount

/-! # The short-time positive Fisher budget on the actual retained grid -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem dense_short_tb_entry_symm {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (Φ : ℝ→ℝ→Phase→Phase)
    (m : ℕ) (t : ℝ) (a b : Phase) :
    infoGramShortTbEntry f Φ m t a b = infoGramShortTbEntry f Φ m t b a := by
  let μ := vlasovMeasure f 0
  let J (p q : Phase) := J_kernel (pulledBackKernel 2 f Φ) t p q
  let F (p : Phase×Phase) := bumpAt m a p.1*bumpAt m b p.2*J p.1 p.2
  have h := integral_prod_swap (μ:=μ) (ν:=μ) F
  unfold infoGramShortTbEntry
  calc
    _ = ∫ p : Phase×Phase,F p.swap ∂(μ.prod μ) := h.symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p=>by
        change bumpAt m a p.2*bumpAt m b p.1*J p.2 p.1 =
          bumpAt m b p.1*bumpAt m a p.2*J p.1 p.2
        have hJ : J p.2 p.1 = J p.1 p.2 := dense_J_kernel_symm _ _ _
        rw [hJ,mul_comm (bumpAt m a p.2)]

/-- The positive spectral gain comes from the two retained groups, in
the original posterior coordinates. Both pair sums use the genuine
acute short-time kernel. Only the final score comparison remains an
explicit matrix input here. -/
theorem dense_short_positive_of_retained_grid {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (Φ : ℝ→ℝ→Phase→Phase)
    {ell N k : ℕ} (D : ParameterizedLaw ell) (a t : ℝ) (m : ℕ)
    (η : ParameterSpace ell) (C : Finset Phase) (side : Phase→Bool)
    (e : Fin (Fintype.card {x // x∈C}) ↪ Fin ell)
    {ξ c d E B : ℝ} (hξ : 0<ξ) (hc : 0<c) (ht : 0≤t) (hm : 1≤m)
    (hsmall : 32*d*ξ≤c) (hlarge : 32*(E+B)≤c*ξ^6*(t*Real.log m))
    (hcross : c*ξ^6*(t*Real.log m) ≤
      ∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1≠side p.2),(infoGramShortTbEntry f Φ m t q.1 q.2)^2)
    (hdiag : (∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1=side p.2),
      (infoGramShortTbEntry f Φ m t q.1 q.2)^2) ≤ d*ξ^7*(t*Real.log m)+B)
    (hcomp :
      let Y : RieszChaos.Proofs.Mat (Fintype.card {x // x∈C}) :=
        fun i j=>-infoGramShortTbEntry f Φ m t (denseRetainedCen C i) (denseRetainedCen C j)
      matrixHSSq ((posteriorMatrixDifference D a N k t η).submatrix e e-Y)≤E) :
    c*ξ^6*(t*Real.log m)/8 ≤ posteriorPositivePartHSSq D a N k t η := by
  let X := posteriorMatrixDifference D a N k t η
  let J := infoGramShortTbEntry f Φ m t
  let Y : RieszChaos.Proofs.Mat (Fintype.card {x // x∈C}) :=
    fun i j=>-J (denseRetainedCen C i) (denseRetainedCen C j)
  have hY : IsSelfAdjoint Y := by
    change Y.conjTranspose=Y
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,Y]
    exact congrArg Neg.neg (dense_short_tb_entry_symm Φ m t _ _)
  have hX : IsSelfAdjoint X := RieszChaos.Proofs.dense_fisher_difference_selfAdjoint D a t η
  have hX' : IsSelfAdjoint (X.submatrix e e) := (show X.IsHermitian from hX).submatrix e
  obtain ⟨h₁,h₂⟩ := dense_retained_matrix_parts C J side
  have hlog : 0≤Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have h := RieszChaos.Proofs.dense_positive_from_diagonal_budget (X.submatrix e e) Y
    hX' hY (side ∘ denseRetainedCen C) hξ hc (mul_nonneg ht hlog) hsmall hlarge
    (hcross.trans_eq h₁.symm) (h₂.le.trans hdiag) hcomp
  exact h.trans (RieszChaos.Proofs.dense_positive_compression e X hX)

end RieszChaos.ProofsB
