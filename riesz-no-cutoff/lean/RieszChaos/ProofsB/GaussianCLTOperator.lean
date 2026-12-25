module

public import RieszChaos.ProofsB.GaussianLossMain
public import RieszChaos.ProofsB.GaussianLawIdentities
public import RieszChaos.ProofsB.GaussianCLTAssembly
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Small-time operator-norm control for the tube covariance matrix

The Duhamel integral equation gives `‖U_{τ,0} - 1‖ ≤ C τ`; hence
`‖U_{τ,0} U_{τ,0}^* - 1‖ → 0`, and every eigenvalue of the compressed
tube covariance matrix `B` tends to zero.  In particular the matrix
operator norm `‖B‖` is an explicit `CB` for the replacement estimate and
tends to zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Pointwise Duhamel bound `‖U_{τ,0} - 1‖ ≤ M_T M_U τ` for `0 ≤ τ ≤ T`. -/
lemma norm_Ufam_sub_one_le (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    {τ MT MU : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T)
    (hMT0 : 0 ≤ MT) (hMU0 : 0 ≤ MU)
    (hMT : ∀ s ∈ profileTimeInterval T, ‖D.Tfam s‖ ≤ MT)
    (hMU : ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ MU) :
    ‖D.Ufam τ 0 - 1‖ ≤ MT * MU * τ := by
  classical
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hτ : τ ∈ profileTimeInterval T := ⟨hτ0, by linarith⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hint : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 τ :=
    D.propagator.integrable 0 h0 τ hτ x
  have hintnorm : IntervalIntegrable (fun r : ℝ => ‖D.Tfam r (D.Ufam r 0 x)‖) volume 0 τ :=
    hint.norm
  have heq := D.propagator.integral_eq 0 h0 τ hτ x
  have hsub : (D.Ufam τ 0 - 1) x = -∫ r in (0 : ℝ)..τ, D.Tfam r (D.Ufam r 0 x) := by
    change D.Ufam τ 0 x - x = -∫ r in (0 : ℝ)..τ, D.Tfam r (D.Ufam r 0 x)
    rw [heq]
    abel
  rw [hsub, norm_neg]
  have hstep : ‖∫ r in (0 : ℝ)..τ, D.Tfam r (D.Ufam r 0 x)‖ ≤
      ∫ r in (0 : ℝ)..τ, ‖D.Tfam r (D.Ufam r 0 x)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hτ0
  have hmono : ∫ r in (0 : ℝ)..τ, ‖D.Tfam r (D.Ufam r 0 x)‖ ≤
      ∫ _r in (0 : ℝ)..τ, MT * MU * ‖x‖ := by
    refine intervalIntegral.integral_mono_on hτ0 hintnorm intervalIntegrable_const ?_
    intro r hr
    have hrp : r ∈ profileTimeInterval T := ⟨hr.1, hr.2.trans (by linarith)⟩
    calc ‖D.Tfam r (D.Ufam r 0 x)‖
        ≤ ‖D.Tfam r‖ * ‖D.Ufam r 0 x‖ := (D.Tfam r).le_opNorm _
      _ ≤ MT * (MU * ‖x‖) := by
          refine mul_le_mul (hMT r hrp) ?_ (norm_nonneg _) hMT0
          calc ‖D.Ufam r 0 x‖ ≤ ‖D.Ufam r 0‖ * ‖x‖ := (D.Ufam r 0).le_opNorm x
            _ ≤ MU * ‖x‖ := mul_le_mul_of_nonneg_right (hMU r hrp) (norm_nonneg _)
      _ = MT * MU * ‖x‖ := by ring
  rw [intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  calc ‖∫ r in (0 : ℝ)..τ, D.Tfam r (D.Ufam r 0 x)‖
      ≤ ∫ r in (0 : ℝ)..τ, ‖D.Tfam r (D.Ufam r 0 x)‖ := hstep
    _ ≤ τ * (MT * MU * ‖x‖) := hmono
    _ = (MT * MU * τ) * ‖x‖ := by ring

/-- Sequence form: if `τ n → 0` eventually in `(0,T]`, then
`U_{τ n,0} → 1` in operator norm. -/
lemma tendsto_Ufam_sub_one_opNorm_zero (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    {τ : ℕ → ℝ} (hτ : ∀ᶠ n : ℕ in atTop, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖D.Ufam (τ n) 0 - 1‖) atTop (𝓝 0) := by
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss D hT
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hT
  have hbound : ∀ᶠ n : ℕ in atTop, ‖D.Ufam (τ n) 0 - 1‖ ≤ MT * MU * τ n := by
    filter_upwards [hτ] with n hn
    exact norm_Ufam_sub_one_le D hT hn.1.le hn.2 hMT0 hMU0 hMT hMU
  have hlim : Tendsto (fun n : ℕ => MT * MU * τ n) atTop (𝓝 0) := by
    have := hτ0.const_mul (MT * MU)
    simpa using this
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-- Pointwise bound `‖U U^* - 1‖ ≤ ‖U - 1‖ (‖U‖ + 1)`. -/
lemma norm_sigma_sub_one_le (D : LinearisedPropagatorData 2 T f) (τ : ℝ) :
    ‖D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1‖ ≤
      ‖D.Ufam τ 0 - 1‖ * (‖D.Ufam τ 0‖ + 1) := by
  classical
  let U : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) := D.Ufam τ 0
  have hstar_norm : ‖ContinuousLinearMap.adjoint U‖ = ‖U‖ :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map U
  have hsub_adj : ContinuousLinearMap.adjoint (U - 1) =
      ContinuousLinearMap.adjoint U - 1 := by
    simp
  have hstar_sub_norm : ‖ContinuousLinearMap.adjoint U - 1‖ = ‖U - 1‖ := by
    rw [← hsub_adj]
    exact (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (U - 1)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hsplit : (U ∘L (ContinuousLinearMap.adjoint U) - 1) x =
      (U - 1) ((ContinuousLinearMap.adjoint U) x) +
        (ContinuousLinearMap.adjoint U - 1) x := by
    change U (ContinuousLinearMap.adjoint U x) - x =
      (U (ContinuousLinearMap.adjoint U x) - ContinuousLinearMap.adjoint U x) +
        (ContinuousLinearMap.adjoint U x - x)
    abel
  rw [hsplit]
  calc ‖(U - 1) ((ContinuousLinearMap.adjoint U) x) +
        (ContinuousLinearMap.adjoint U - 1) x‖
      ≤ ‖(U - 1) ((ContinuousLinearMap.adjoint U) x)‖ +
          ‖(ContinuousLinearMap.adjoint U - 1) x‖ := norm_add_le _ _
    _ ≤ ‖U - 1‖ * ‖ContinuousLinearMap.adjoint U x‖ +
          ‖ContinuousLinearMap.adjoint U - 1‖ * ‖x‖ := by
          exact add_le_add ((U - 1).le_opNorm _)
            ((ContinuousLinearMap.adjoint U - 1).le_opNorm _)
    _ ≤ ‖U - 1‖ * (‖U‖ * ‖x‖) + ‖U - 1‖ * ‖x‖ := by
          rw [hstar_sub_norm]
          have h1 : ‖ContinuousLinearMap.adjoint U x‖ ≤ ‖U‖ * ‖x‖ := by
            calc ‖ContinuousLinearMap.adjoint U x‖
                ≤ ‖ContinuousLinearMap.adjoint U‖ * ‖x‖ :=
                  (ContinuousLinearMap.adjoint U).le_opNorm x
              _ = ‖U‖ * ‖x‖ := by rw [hstar_norm]
          exact add_le_add
            (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (le_refl _)
    _ = (‖U - 1‖ * (‖U‖ + 1)) * ‖x‖ := by ring

/-- Sequence form: `‖U_{τ n} U_{τ n}^* - 1‖ → 0`. -/
lemma tendsto_sigma_sub_one_opNorm_zero (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    {τ : ℕ → ℝ} (hτ : ∀ᶠ n : ℕ in atTop, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      ‖D.Ufam (τ n) 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam (τ n) 0)) - 1‖)
      atTop (𝓝 0) := by
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hT
  have hUsub := tendsto_Ufam_sub_one_opNorm_zero D hT hτ hτ0
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖D.Ufam (τ n) 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam (τ n) 0)) - 1‖ ≤
        ‖D.Ufam (τ n) 0 - 1‖ * (MU + 1) := by
    filter_upwards [hτ] with n hn
    have hU : ‖D.Ufam (τ n) 0‖ ≤ MU := hMU (τ n) ⟨hn.1.le, by linarith [hn.2]⟩
    exact (norm_sigma_sub_one_le D (τ n)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have hlim : Tendsto (fun n : ℕ => ‖D.Ufam (τ n) 0 - 1‖ * (MU + 1)) atTop (𝓝 0) := by
    simpa using hUsub.mul_const (MU + 1)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

/-- Every eigenvalue of the tube covariance matrix is bounded by the operator
norm of `U_τ U_τ^* - 1`. -/
lemma abs_eigenvalue_tubeCovMatrix_le_opNorm
    (D : LinearisedPropagatorData 2 T f) [hfin : IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} (τ : ℝ) (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    (i : Fin l) :
    |(gaussPLTubeCovMatrix_isHermitian D τ φ hφ).eigenvalues i| ≤
      ‖D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1‖ := by
  classical
  set μ : Measure Phase := vlasovMeasure f 0
  set B := gaussPLTubeCovMatrix D τ φ hφ
  set hB := gaussPLTubeCovMatrix_isHermitian D τ φ hφ
  let b : Euc l := hB.eigenvectorBasis i
  have hnorm : ‖b‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  have hmul : B *ᵥ b.ofLp = hB.eigenvalues i • b.ofLp := by
    simpa [b, B, hB] using hB.mulVec_eigenvectorBasis i
  have hBval : matQuad B b = hB.eigenvalues i := by
    rw [matQuad]
    have hcoord : Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B b =
        hB.eigenvalues i • b := by
      apply WithLp.ofLp_injective
      simpa using hmul
    rw [hcoord, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hform := matQuad_tubeCovMatrix_eq (τ := τ) D φ hφ horth b
  rw [hBval] at hform
  let v : Lp ℝ 2 μ := ∑ a : Fin l, b.ofLp a •
    (centredTestClass μ (φ a) (hφ a) : Lp ℝ 2 μ)
  have hvn2 : ‖v‖ ^ 2 = 1 := by
    have h := tubeVec_norm_sq (f := f) φ hφ horth b
    have h' : ‖v‖ ^ 2 = ‖b‖ ^ 2 := by simpa [v, μ] using h
    rw [h', hnorm]
    norm_num
  have hvnorm : ‖v‖ = 1 := by
    have h0 : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith
  have hform' : hB.eigenvalues i =
      ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0)) v‖ ^ 2 - 1 := by
    have hb2 : ‖b‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    have h := hform
    rw [hb2] at h
    simpa [v, μ] using h
  let P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1
  have hPinner : ⟪v, P v⟫_ℝ =
      ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0)) v‖ ^ 2 - 1 := by
    have hPv : P v = D.Ufam τ 0 ((ContinuousLinearMap.adjoint (D.Ufam τ 0)) v) - v := rfl
    rw [hPv, inner_sub_right]
    have hTT : ⟪v, D.Ufam τ 0 ((ContinuousLinearMap.adjoint (D.Ufam τ 0)) v)⟫_ℝ =
        ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0)) v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have h := ContinuousLinearMap.adjoint_inner_right
        (A := ContinuousLinearMap.adjoint (D.Ufam τ 0)) v
        (ContinuousLinearMap.adjoint (D.Ufam τ 0) v)
      calc ⟪v, D.Ufam τ 0 ((ContinuousLinearMap.adjoint (D.Ufam τ 0)) v)⟫_ℝ
          = ⟪v, (ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (D.Ufam τ 0)))
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0)) v)⟫_ℝ := by
              rw [ContinuousLinearMap.adjoint_adjoint]
        _ = ⟪(ContinuousLinearMap.adjoint (D.Ufam τ 0)) v,
              (ContinuousLinearMap.adjoint (D.Ufam τ 0)) v⟫_ℝ := h
    rw [hTT, real_inner_self_eq_norm_sq, hvnorm]
    norm_num
  have hval : hB.eigenvalues i = ⟪v, P v⟫_ℝ := hform'.trans hPinner.symm
  rw [hval]
  calc |⟪v, P v⟫_ℝ| ≤ ‖v‖ * ‖P v‖ := abs_real_inner_le_norm v (P v)
    _ ≤ ‖v‖ * (‖P‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg v)
    _ = ‖P‖ := by rw [hvnorm]; ring

/-- Matrix operator norm bound from the eigenvalue bounds. -/
lemma matrix_norm_le_of_eigenvalues_abs_le {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin l, |hB.eigenvalues i| ≤ C) :
    ‖B‖ ≤ C := by
  classical
  let U := hB.eigenvectorUnitary
  let e := hB.eigenvalues
  have hspec : B = (U : Matrix (Fin l) (Fin l) ℝ) *
      Matrix.diagonal e * star (U : Matrix (Fin l) (Fin l) ℝ) := by
    simpa [U, e, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  rw [hspec]
  rw [show star (U : Matrix (Fin l) (Fin l) ℝ) =
        ((star U : unitary (Matrix (Fin l) (Fin l) ℝ)) : Matrix (Fin l) (Fin l) ℝ) from rfl,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr h

/-- Matrix operator norm of the tube covariance matrix is bounded by the
operator norm of `U_τ U_τ^* - 1`. -/
lemma norm_tubeCovMatrix_le_opNorm
    (D : LinearisedPropagatorData 2 T f) [hfin : IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} (τ : ℝ) (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a))) :
    ‖gaussPLTubeCovMatrix D τ φ hφ‖ ≤
      ‖D.Ufam τ 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam τ 0)) - 1‖ := by
  refine matrix_norm_le_of_eigenvalues_abs_le _ (gaussPLTubeCovMatrix_isHermitian D τ φ hφ)
    (norm_nonneg _) ?_
  intro i
  exact abs_eigenvalue_tubeCovMatrix_le_opNorm D τ φ hφ horth i

/-- The `CB` operator bound for `Matrix.toEuclideanCLM B` with
`CB = ‖B‖`. -/
lemma toEuclideanCLM_norm_le_of_matrix_norm {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) :
    ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ ‖B‖ * ‖x‖ := by
  intro x
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ = ‖B‖ := rfl
  calc ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖
      ≤ ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖ * ‖x‖ :=
        (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B).le_opNorm x
    _ = ‖B‖ * ‖x‖ := by rw [hnorm]

/-- Sequence small-time bound on the matrix operator norm of the tube
covariance matrix. -/
lemma tendsto_tubeCovMatrix_norm_zero
    (D : LinearisedPropagatorData 2 T f) [hfin : IsFiniteMeasure (vlasovMeasure f 0)] (hT : 0 < T)
    {l : ℕ → ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ᶠ n : ℕ in atTop, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (φ : ∀ n : ℕ, Fin (l n) → Phase → ℝ)
    (hφ : ∀ n : ℕ, ∀ a : Fin (l n), IsCentredTest (vlasovMeasure f 0) (φ n a))
    (horth : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l n) => centredTestClass (vlasovMeasure f 0) (φ n a) (hφ n a))) :
    Tendsto (fun n : ℕ =>
      ‖gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)‖) atTop (𝓝 0) := by
  have hP := tendsto_sigma_sub_one_opNorm_zero D hT hτ hτ0
  have hbound : ∀ᶠ n : ℕ in atTop,
      ‖gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)‖ ≤
        ‖D.Ufam (τ n) 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam (τ n) 0)) - 1‖ := by
    filter_upwards with n
    exact norm_tubeCovMatrix_le_opNorm D (τ n) (φ n) (hφ n) (horth n)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hP

/-- Uniform small-time bound on all eigenvalues of the tube covariance
matrix. -/
lemma eventually_abs_eigenvalue_tubeCovMatrix_le
    (D : LinearisedPropagatorData 2 T f) [hfin : IsFiniteMeasure (vlasovMeasure f 0)] (hT : 0 < T)
    {l : ℕ → ℕ} {τ : ℕ → ℝ}
    (hτ : ∀ᶠ n : ℕ in atTop, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (φ : ∀ n : ℕ, Fin (l n) → Phase → ℝ)
    (hφ : ∀ n : ℕ, ∀ a : Fin (l n), IsCentredTest (vlasovMeasure f 0) (φ n a))
    (horth : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l n) => centredTestClass (vlasovMeasure f 0) (φ n a) (hφ n a)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (l n),
      |(gaussPLTubeCovMatrix_isHermitian D (τ n) (φ n) (hφ n)).eigenvalues i| ≤ ε := by
  have hP := tendsto_sigma_sub_one_opNorm_zero D hT hτ hτ0
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖D.Ufam (τ n) 0 ∘L (ContinuousLinearMap.adjoint (D.Ufam (τ n) 0)) - 1‖ ≤ ε := by
    exact ((tendsto_order.mp hP).2 ε hε).mono fun n hn => le_of_lt hn
  filter_upwards [hev] with n hn i
  exact (abs_eigenvalue_tubeCovMatrix_le_opNorm D (τ n) (φ n) (hφ n) (horth n) i).trans hn

end

end RieszChaos.PathLossMixture
