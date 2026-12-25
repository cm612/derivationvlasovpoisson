module

public import RieszChaos.Loss.TubesDefs

/-!
# `tb_three_restricted`: the three-choice absorption at one time

This is the proof of `tube_three_choices_lower_of_hs` (Loss/Tubes.lean:1077) for a single
time `t`: the negative-`J` lower bound and the Hilbert–Schmidt bound are assumed only at `t`.
The proof uses nothing else at other times.  The constant `C` (the `O(t²)` bound of the
Schatten remainders, `lemma_schatten_c2`) is given as an argument, so it is independent of `t`.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set
open scoped InnerProduct InnerProductSpace BigOperators MatrixOrder Matrix ENNReal

namespace RieszChaos

/-- Absorption of the three tube choices at one time `t`, from the lower bound for `-J_t`. -/
theorem tb_three_restricted {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f)
    [hμ : IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → centredL2 (vlasovMeasure f 0))
    (hφ : Orthonormal ℝ φ) {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (hc : 0 < c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hJ : c * t * Real.log (m : ℝ) ≤
      tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ)
    (hRadj : IsHilbertSchmidt (schattenAdjointRemainder D t))
    (hRcov : IsHilbertSchmidt (schattenCovarianceRemainder D t))
    (C : ℝ) (hC0 : 0 ≤ C)
    (hRbound : hsNorm (schattenAdjointRemainder D t) hRadj +
      hsNorm (schattenCovarianceRemainder D t) hRcov ≤ C * t ^ 2) :
    ∀ choice : TubeOperatorChoice,
      (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) - C ^ 2 * t ^ 4 ≤
        tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam choice t) φ := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := hμ
  have ht0' : 0 ≤ t := ht.1
  have hlog0 : 0 ≤ Real.log (m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have hphiAmb : Orthonormal ℝ (fun a => (φ a : Lp ℝ 2 (vlasovMeasure f 0))) :=
    orthonormal_coe_centredL2 hφ
  have hnegJ : tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t = -J_t D.Tfam t := rfl
  have hSneg : c * t * Real.log (m : ℝ) ≤
      tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ := hJ
  have hremSq : ∀ (R : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
      (hRHS : IsHilbertSchmidt R),
      hsNorm R hRHS ≤ C * t ^ 2 → hsNormSq R hRHS ≤ C ^ 2 * t ^ 4 := by
    intro R hRHS hle
    have hR0 : 0 ≤ hsNorm R hRHS := hsNorm_nonneg R hRHS
    have hCt0 : 0 ≤ C * t ^ 2 := mul_nonneg hC0 (sq_nonneg t)
    have hsq : hsNorm R hRHS ^ 2 ≤ (C * t ^ 2) ^ 2 := by
      nlinarith
    rw [← hsNorm_sq R hRHS]
    nlinarith
  intro choice
  cases choice with
  | negJ =>
      have hhalf : (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) - C ^ 2 * t ^ 4 ≤
          c * t * Real.log (m : ℝ) := by
        have h1 : 0 ≤ (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) := by positivity
        have h2 : 0 ≤ C ^ 2 * t ^ 4 := by positivity
        nlinarith
      exact hhalf.trans hSneg
  | covariance =>
      have hOp := tubeOperator_covariance_eq D t
      have hRle : hsNorm (schattenCovarianceRemainder D t) hRcov ≤ C * t ^ 2 := by
        have hnonneg : 0 ≤ hsNorm (schattenAdjointRemainder D t) hRadj :=
          hsNorm_nonneg _ _
        linarith
      have hSbound := hremSq (schattenCovarianceRemainder D t) hRcov hRle
      have hlow := matrixSqSum_add_hs_lower (-J_t D.Tfam t)
        (schattenCovarianceRemainder D t) hRcov
        (fun a => (φ a : Lp ℝ 2 (vlasovMeasure f 0))) hphiAmb
      have hlow' : (1 / 2 : ℝ) * tubeMatrixSqSum
            (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ -
            hsNormSq (schattenCovarianceRemainder D t) hRcov ≤
          tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.covariance t) φ := by
        rw [hOp]
        simpa [tubeMatrixSqSum, hnegJ] using hlow
      have hhalf : (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) ≤
          (1 / 2 : ℝ) * tubeMatrixSqSum
            (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ := by
        linarith [hSneg]
      linarith
  | adjoint =>
      have hOp := tubeOperator_adjoint_eq D t
      have hRle : hsNorm (schattenAdjointRemainder D t) hRadj ≤ C * t ^ 2 := by
        have hnonneg : 0 ≤ hsNorm (schattenCovarianceRemainder D t) hRcov :=
          hsNorm_nonneg _ _
        linarith
      have hSbound := hremSq (schattenAdjointRemainder D t) hRadj hRle
      have hlow := matrixSqSum_add_hs_lower (-J_t D.Tfam t)
        (schattenAdjointRemainder D t) hRadj
        (fun a => (φ a : Lp ℝ 2 (vlasovMeasure f 0))) hphiAmb
      have hlow' : (1 / 2 : ℝ) * tubeMatrixSqSum
            (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ -
            hsNormSq (schattenAdjointRemainder D t) hRadj ≤
          tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.adjoint t) φ := by
        rw [hOp]
        simpa [tubeMatrixSqSum, hnegJ] using hlow
      have hhalf : (1 / 2 : ℝ) * c * t * Real.log (m : ℝ) ≤
          (1 / 2 : ℝ) * tubeMatrixSqSum
            (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.negJ t) φ := by
        linarith [hSneg]
      linarith

end RieszChaos
