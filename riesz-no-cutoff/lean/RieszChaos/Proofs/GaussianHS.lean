module

public import RieszChaos.Proofs.GaussianPrecisionMatrix

@[expose] public section

namespace RieszChaos.Proofs
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

theorem hsSq_transpose {ell : ℕ} (A : Mat ell) : matrixHSSq Aᵀ = matrixHSSq A := by
  simp only [matrixHSSq,Matrix.transpose_apply]
  exact Finset.sum_comm

theorem hsSq_conjTranspose {ell : ℕ} (A : Mat ell) : matrixHSSq Aᴴ=matrixHSSq A := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,hsSq_transpose]

theorem hsSq_mul_left {ell : ℕ} (A B : Mat ell) :
    matrixHSSq (A*B) ≤ ‖A‖^2*matrixHSSq B := by
  unfold matrixHSSq
  rw [Finset.sum_comm (f := fun i j => ((A*B) i j)^2),Finset.sum_comm (f := fun i j => (B i j)^2),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let x := WithLp.toLp 2 (fun i => B i j)
  have h := Matrix.l2_opNorm_mulVec A x.ofLp
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h'
  change (∑ i, (A *ᵥ x.ofLp) i ^ 2) ≤ _ at h'
  simpa [x,Matrix.mul_apply,Matrix.mulVec,dotProduct] using h'

theorem hsSq_mul_right {ell : ℕ} (A B : Mat ell) :
    matrixHSSq (A*B) ≤ ‖B‖^2*matrixHSSq A := by
  have h := hsSq_mul_left Bᴴ Aᴴ
  rw [←Matrix.conjTranspose_mul,hsSq_conjTranspose,hsSq_conjTranspose,Matrix.l2_opNorm_conjTranspose] at h
  exact h

theorem hsSq_congruence {ell : ℕ} (R A : Mat ell) :
    matrixHSSq (Rᴴ*A*R) ≤ ‖R‖^4*matrixHSSq A := by
  calc
    _ ≤ ‖R‖^2*matrixHSSq (Rᴴ*A) := hsSq_mul_right _ _
    _ ≤ ‖R‖^2*(‖Rᴴ‖^2*matrixHSSq A) := mul_le_mul_of_nonneg_left (hsSq_mul_left _ _) (by positivity)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

theorem hsSq_diagonal {ell : ℕ} (a : Fin ell → ℝ) :
    matrixHSSq (Matrix.diagonal a) = ∑ i, (a i)^2 := by
  classical
  unfold matrixHSSq
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · simp

theorem hsSq_eq_trace {ell : ℕ} (A : Mat ell) :
    matrixHSSq A = (A*Aᴴ).trace := by
  simp [matrixHSSq,Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_eq_transpose_of_trivial,pow_two]

theorem trace_mul_psd_nonneg {ell : ℕ} (A B : Mat ell)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0≤(A*B).trace := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hS2 : S*S=A := CFC.sqrt_mul_sqrt_self _ hA.nonneg
  have hs : (S*B*Sᴴ).PosSemidef := hB.mul_mul_conjTranspose_same S
  have he : (S*B*Sᴴ).trace=(A*B).trace := by
    rw [hS.isHermitian,Matrix.trace_mul_cycle,hS2]
  rw [←he]
  exact hs.trace_nonneg

theorem trace_mul_sq_le {ell : ℕ} (A B : Mat ell) :
    (A*B).trace^2 ≤ matrixHSSq A*matrixHSSq B := by
  classical
  have he : (A*B).trace = ∑ p : Fin ell × Fin ell, A p.1 p.2*B p.2 p.1 := by
    simp [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [he]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun p : Fin ell × Fin ell => A p.1 p.2) (fun p : Fin ell × Fin ell => B p.2 p.1)
  simpa [Fintype.sum_prod_type,matrixHSSq,Finset.sum_comm (f := fun i j => B j i ^ 2)] using h

/-- If a self-adjoint X is dominated by a PSD Y, the squared HS norm of
its positive part is at most the squared HS norm of Y. -/
theorem hsSq_positivePart_le {ell : ℕ} (X Y : Mat ell) (hX : IsSelfAdjoint X)
    (hY : Y.PosSemidef) (hYX : (Y-X).PosSemidef) :
    matrixHSSq (matrixPositivePart X) ≤ matrixHSSq Y := by
  let P := matrixPositivePart X
  have hP : P.PosSemidef := (CFC.posPart_nonneg X).posSemidef
  have hI : (P*X).trace=matrixHSSq P := by
    have he : X = P-X⁻ := (CFC.posPart_sub_negPart X hX).symm
    have hp : P*X⁻=0 := CFC.posPart_mul_negPart X
    conv_lhs => rw [he,Matrix.mul_sub,hp,sub_zero]
    rw [hsSq_eq_trace,hP.isHermitian]
  have hnon := trace_mul_psd_nonneg P (Y-X) hP hYX
  rw [Matrix.mul_sub,Matrix.trace_sub,hI] at hnon
  have hle : matrixHSSq P≤(P*Y).trace := sub_nonneg.mp hnon
  have hc := trace_mul_sq_le P Y
  have hp0 := matrixHSSq_nonneg P
  by_cases hz : matrixHSSq P=0
  · rw [hz]; exact matrixHSSq_nonneg _
  · have hpos : 0<matrixHSSq P := lt_of_le_of_ne hp0 (Ne.symm hz)
    have hsq : matrixHSSq P^2≤matrixHSSq P*matrixHSSq Y :=
      (pow_le_pow_left₀ hp0 hle 2).trans hc
    exact (le_of_mul_le_mul_left (by simpa [pow_two] using hsq) hpos)

set_option maxHeartbeats 600000 in
theorem hsSq_precision_gap {ell : ℕ} (B₀ B₁ R : Mat ell) (v : Fin ell → ℝ≥0)
    (oneSided : Bool) (C c : ℝ) (hC : 0<C) (hc : 0<c)
    (hv : ∀ i, c/C≤(v i:ℝ))
    (hR0 : Rᴴ*R=B₀) (hR1 : B₁=Rᴴ*Matrix.diagonal (fun i => (v i:ℝ)⁻¹)*R)
    (hR : ‖R‖^2≤C) :
    matrixHSSq (if oneSided then matrixPositivePart (B₁-B₀) else B₁-B₀) ≤
      (C^2*(C/c)^2)*∑ i, (selectedGap oneSided (v i))^2 := by
  let δ := fun i => (v i:ℝ)⁻¹-1
  let δp := fun i => max (δ i) 0
  let X := B₁-B₀
  have hX : X = Rᴴ*Matrix.diagonal δ*R := by
    have hd : Matrix.diagonal δ = Matrix.diagonal (fun i => (v i:ℝ)⁻¹)-1 := by
      rw [←Matrix.diagonal_one,←Matrix.diagonal_sub]
    rw [hd,show X=B₁-B₀ from rfl,hR1,←hR0]
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
  let Y := Rᴴ*Matrix.diagonal δp*R
  have hY : Y.PosSemidef := (Matrix.PosSemidef.diagonal (fun i => le_max_right _ _)).conjTranspose_mul_mul_same R
  have hYX : (Y-X).PosSemidef := by
    have hdiag : (Matrix.diagonal (δp-δ)).PosSemidef := Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (le_max_left (δ i) 0))
    have he : Y-X = Rᴴ*Matrix.diagonal (δp-δ)*R := by
      have hdEq : Matrix.diagonal (δp - δ) = Matrix.diagonal δp - Matrix.diagonal δ := by
        ext i j
        by_cases h : i=j
        · subst j; simp
        · simp [Matrix.diagonal_apply_ne _ h]
      rw [show Y=Rᴴ*Matrix.diagonal δp*R from rfl,hX,hdEq]
      noncomm_ring
    rw [he]
    exact hdiag.conjTranspose_mul_mul_same R
  have hXS : IsSelfAdjoint X := by rw [hX]; exact Matrix.isHermitian_conjTranspose_mul_mul _ (Matrix.isHermitian_diagonal δ)
  let δs := if oneSided then δp else δ
  have hmain : matrixHSSq (if oneSided then matrixPositivePart X else X) ≤ ‖R‖^4*∑ i, (δs i)^2 := by
    cases oneSided
    · simp only [Bool.false_eq_true,if_false,δs]
      rw [hX,←hsSq_diagonal]
      exact hsSq_congruence _ _
    · simp only [if_true,δs]
      apply (hsSq_positivePart_le X Y hXS hY hYX).trans
      rw [←hsSq_diagonal]
      exact hsSq_congruence _ _
  have hδ (i : Fin ell) : δs i = selectedGap oneSided (v i)/(v i:ℝ) := by
    have hp : 0<(v i:ℝ) := (div_pos hc hC).trans_le (hv i)
    have hδ' : δ i = (1-(v i:ℝ))/(v i:ℝ) := by dsimp [δ]; field_simp
    cases oneSided
    · simp [δs,selectedGap,hδ']
    · simp [δs,selectedGap,δp,hδ']
      by_cases h : (v i:ℝ)≤1
      · rw [max_eq_left (div_nonneg (by linarith) hp.le),max_eq_left (by linarith)]
      · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le),max_eq_right (by linarith),zero_div]
  have hsum : (∑ i, (δs i)^2) ≤ (C/c)^2 * ∑ i, (selectedGap oneSided (v i))^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hδ,div_eq_mul_inv,mul_pow,mul_comm]
    have hinv : (v i:ℝ)⁻¹≤C/c := by
      have hv' : 0<(v i:ℝ) := (div_pos hc hC).trans_le (hv i)
      rw [←one_div]
      apply (div_le_iff₀ hv').2
      have hh := (div_le_iff₀ hC).1 (hv i)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).2
      simpa [mul_comm] using hh
    gcongr
  exact hmain.trans (by
    calc
      _ ≤ C^2*((C/c)^2*∑ i, (selectedGap oneSided (v i))^2) := by
        apply mul_le_mul _ hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        rw [show ‖R‖^4=(‖R‖^2)^2 by ring]; gcongr
      _ = _ := by ring)

end RieszChaos.Proofs
