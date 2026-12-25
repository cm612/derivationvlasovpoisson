module

public import RieszChaos.ProofsB.GaussianChi2CLT
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real Complex
open scoped InnerProductSpace RealInnerProductSpace NNReal Topology Matrix

namespace RieszChaos.ProofsB

noncomputable section

lemma sumNorm_pi_stdGaussian {l : ℕ} (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹) :
    (Measure.pi (fun _ : Fin (n + 1) => stdGaussian (EuclideanSpace ℝ (Fin l)))).map
      (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) => s • ∑ i, X i) =
      stdGaussian (EuclideanSpace ℝ (Fin l)) := by
  classical
  apply Measure.ext_of_charFun
  funext v
  have hmap_meas : Measurable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) =>
      s • ∑ i, X i) := by fun_prop
  rw [charFun_apply, charFun_apply]
  rw [integral_map hmap_meas.aemeasurable (by fun_prop)]
  have hfun : ∀ X : Fin (n + 1) → EuclideanSpace ℝ (Fin l),
      cexp ((⟪s • ∑ i, X i, v⟫_ℝ : ℂ) * Complex.I) =
        ∏ i : Fin (n + 1), cexp ((⟪s • X i, v⟫_ℝ : ℂ) * Complex.I) := by
    intro X
    have hinner : ⟪s • ∑ i, X i, v⟫_ℝ = ∑ i : Fin (n + 1), s * ⟪X i, v⟫_ℝ := by
      rw [real_inner_smul_left, sum_inner, Finset.mul_sum]
    have hinner2 : ∀ i : Fin (n + 1), ⟪s • X i, v⟫_ℝ = s * ⟪X i, v⟫_ℝ := fun i => by
      rw [real_inner_smul_left]
    simp_rw [hinner2]
    rw [hinner, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp_rw [hfun]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin (n + 1) =>
      stdGaussian (EuclideanSpace ℝ (Fin l)))
    (f := fun i (y : EuclideanSpace ℝ (Fin l)) =>
      cexp ((⟪s • y, v⟫_ℝ : ℂ) * Complex.I))]
  have hfactor : ∀ i : Fin (n + 1),
      (∫ y : EuclideanSpace ℝ (Fin l),
        cexp ((⟪s • y, v⟫_ℝ : ℂ) * Complex.I)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin l)))) =
        cexp (-((‖s • v‖ ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    calc (∫ y : EuclideanSpace ℝ (Fin l),
          cexp ((⟪s • y, v⟫_ℝ : ℂ) * Complex.I)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin l))))
        = ∫ y : EuclideanSpace ℝ (Fin l),
            cexp ((⟪y, s • v⟫_ℝ : ℂ) * Complex.I)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin l))) := by
          congr 1
          funext y
          congr 2
          rw [real_inner_smul_left, real_inner_smul_right]
      _ = charFun (stdGaussian (EuclideanSpace ℝ (Fin l))) (s • v) := rfl
      _ = cexp (-((‖s • v‖ ^ 2 : ℝ) : ℂ) / 2) := by
          rw [charFun_stdGaussian]
          congr 1
          push_cast
          ring
  have hprod_eq : (∏ i : Fin (n + 1),
      (∫ y : EuclideanSpace ℝ (Fin l),
        cexp ((⟪s • y, v⟫_ℝ : ℂ) * Complex.I)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin l))))) =
      ∏ i : Fin (n + 1), cexp (-((‖s • v‖ ^ 2 : ℝ) : ℂ) / 2) :=
    Finset.prod_congr rfl fun i _ => hfactor i
  rw [hprod_eq]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Complex.exp_natCast_mul]
  have hRHS : (∫ x : EuclideanSpace ℝ (Fin l),
        cexp ((⟪x, v⟫_ℝ : ℂ) * Complex.I)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin l)))) =
      cexp (-((‖v‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [← charFun_apply, charFun_stdGaussian]
    congr 1
    push_cast
    ring
  rw [hRHS]
  have hnorm : ‖s • v‖ ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹ * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0, mul_pow, hs2]
  rw [hnorm]
  have hcast : ((n + 1 : ℕ) : ℂ) * (-((((n + 1 : ℕ) : ℝ)⁻¹ * ‖v‖ ^ 2 : ℝ) : ℂ) / 2) =
      -((‖v‖ ^ 2 : ℝ) : ℂ) / 2 := by
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [hcast]

end
end RieszChaos.ProofsB


namespace RieszChaos.ProofsB

noncomputable section

variable {l : ℕ}

/-- The linear map acting diagonally by `sqrt (1 + mu_i)` in the eigenbasis
of a Hermitian matrix. -/
noncomputable def eigenScaleMap (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
    ((hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
      Matrix.diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i)) *
      (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)ᵀ)

lemma eigenScaleMap_apply_basis (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (i : Fin l) :
    eigenScaleMap B hB (hB.eigenvectorBasis i) =
      (Real.sqrt (1 + hB.eigenvalues i)) • hB.eigenvectorBasis i := by
  classical
  let U : Matrix (Fin l) (Fin l) ℝ := (hB.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  have hstar : star U = Uᵀ := by ext i j; simp
  have hU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, hstar] using this
  have hUi : U *ᵥ Pi.single i (1 : ℝ) = (hB.eigenvectorBasis i : Fin l → ℝ) :=
    Matrix.IsHermitian.eigenvectorUnitary_mulVec hB i
  have hUti : Uᵀ *ᵥ (hB.eigenvectorBasis i : Fin l → ℝ) = Pi.single i (1 : ℝ) := by
    rw [← hUi, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hmat : (U * Matrix.diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i)) * Uᵀ) *ᵥ
      (hB.eigenvectorBasis i : Fin l → ℝ) =
      (Real.sqrt (1 + hB.eigenvalues i)) • (hB.eigenvectorBasis i : Fin l → ℝ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUti,
      Matrix.diagonal_mulVec_single]
    have hsingle : Pi.single i (Real.sqrt (1 + hB.eigenvalues i) * 1) =
        Real.sqrt (1 + hB.eigenvalues i) • (Pi.single i (1 : ℝ) : Fin l → ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [hsingle, Matrix.mulVec_smul, hUi]
  -- compare via EuclideanSpace coordinates
  apply PiLp.ext
  intro j
  have hcoord : (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
      (U * Matrix.diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i)) * Uᵀ)
      (hB.eigenvectorBasis i)).ofLp =
      (U * Matrix.diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i)) * Uᵀ) *ᵥ
        (hB.eigenvectorBasis i : Fin l → ℝ) := rfl
  change ((Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
      (U * Matrix.diagonal (fun i => Real.sqrt (1 + hB.eigenvalues i)) * Uᵀ))
      (hB.eigenvectorBasis i)).ofLp j =
      ((Real.sqrt (1 + hB.eigenvalues i)) • hB.eigenvectorBasis i).ofLp j
  rw [hcoord, hmat]
  simp

end
end RieszChaos.ProofsB


namespace RieszChaos.ProofsB

noncomputable section

variable {l : ℕ}

lemma eigenGaussianLaw_eq_stdGaussian_map (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    eigenGaussianLaw B hB =
      (stdGaussian (EuclideanSpace ℝ (Fin l))).map (eigenScaleMap B hB) := by
  classical
  have hLcont : Continuous (eigenScaleMap B hB) := (eigenScaleMap B hB).continuous
  have hTstd_meas : Measurable (fun x : Fin l → ℝ =>
      ∑ i : Fin l, x i • hB.eigenvectorBasis i) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_pi_apply i).smul_const _
  have hcomp : (fun x : Fin l → ℝ =>
        ∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) • hB.eigenvectorBasis i) =
      (eigenScaleMap B hB) ∘ (fun x : Fin l → ℝ =>
        ∑ i : Fin l, x i • hB.eigenvectorBasis i) := by
    funext x
    simp only [Function.comp_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [eigenScaleMap_apply_basis B hB i]
    simp [smul_smul, mul_comm]
  rw [eigenGaussianLaw_map_eq B hB, stdGaussian_map_eigen B hB, hcomp,
    ← Measure.map_map hLcont.measurable hTstd_meas]

lemma sumNorm_pi_eigenGaussianLaw (n : ℕ) (s : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹)
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    (Measure.pi (fun _ : Fin (n + 1) => eigenGaussianLaw B hB)).map
      (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) => s • ∑ i, X i) =
      eigenGaussianLaw B hB := by
  classical
  let L := eigenScaleMap B hB
  have hLmeas : Measurable L := L.continuous.measurable
  have hsum_meas : Measurable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) =>
      s • ∑ i, X i) := by fun_prop
  have hcoord_meas : Measurable (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) =>
      fun i : Fin (n + 1) => L (X i)) := by
    rw [measurable_pi_iff]
    intro i
    exact hLmeas.comp (measurable_pi_apply i)
  have hlin : ∀ X : Fin (n + 1) → EuclideanSpace ℝ (Fin l),
      L (s • ∑ i, X i) = s • ∑ i, L (X i) := by
    intro X
    rw [map_smul, map_sum]
  calc (Measure.pi (fun _ : Fin (n + 1) => eigenGaussianLaw B hB)).map
        (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) => s • ∑ i, X i)
      = (Measure.pi (fun _ : Fin (n + 1) =>
          (stdGaussian (EuclideanSpace ℝ (Fin l))).map L)).map
          (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) => s • ∑ i, X i) := by
        rw [eigenGaussianLaw_eq_stdGaussian_map B hB]
    _ = ((Measure.pi (fun _ : Fin (n + 1) =>
          stdGaussian (EuclideanSpace ℝ (Fin l)))).map
          (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) =>
            fun i => L (X i))).map
          (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) => s • ∑ i, X i) := by
        have hpi := (Measure.pi_map_pi (μ := fun _ : Fin (n + 1) =>
          stdGaussian (EuclideanSpace ℝ (Fin l)))
          (f := fun _ : Fin (n + 1) => L) (fun _ => hLmeas.aemeasurable)).symm
        rw [hpi]
    _ = (Measure.pi (fun _ : Fin (n + 1) =>
          stdGaussian (EuclideanSpace ℝ (Fin l)))).map
          (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) => L (s • ∑ i, X i)) := by
        rw [Measure.map_map hsum_meas hcoord_meas]
        congr 1
        funext X
        simp only [Function.comp_apply]
        rw [hlin]
    _ = ((Measure.pi (fun _ : Fin (n + 1) =>
          stdGaussian (EuclideanSpace ℝ (Fin l)))).map
          (fun X : Fin (n + 1) → EuclideanSpace ℝ (Fin l) => s • ∑ i, X i)).map L := by
        rw [Measure.map_map hLmeas hsum_meas]
        rfl
    _ = (stdGaussian (EuclideanSpace ℝ (Fin l))).map L := by
        rw [sumNorm_pi_stdGaussian n s hs0 hs2]
    _ = eigenGaussianLaw B hB := by
        rw [eigenGaussianLaw_eq_stdGaussian_map B hB]

end
end RieszChaos.ProofsB
