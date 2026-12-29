module

public import RieszChaos.Infra.Isonormal
public import RieszChaos.Infra.Gaussian

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-- The coordinate law of an isonormal sequence is determined by its Gram matrix. -/
theorem varSup_gaussian_sequence {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}
    (hW : IsonormalProcess μ W) (x : ℕ → H)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (b : ℕ → K) (C : K →L[ℝ] K) {ν : Measure (ℕ → ℝ)}
    (hν : GaussianCoordinateLaw b C ν)
    (hc : ∀ i j, ⟪x i, x j⟫_ℝ = ⟪C (b i), b j⟫_ℝ) :
    μ.map (fun z i => W (x i) z) = ν := by
  classical
  apply IsProjectiveLimit.unique (P := gaussianProj b C)
  · intro J
    let e := Fintype.equivFin J
    let a (i : Fin (Fintype.card J)) := x (e.symm i)
    let L : EuclideanSpace ℝ (Fin (Fintype.card J)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
    let S := Matrix.of fun i j : Fin (Fintype.card J) => ⟪a i, a j⟫_ℝ
    let Q := covMatrix b C J
    have hL : Measurable L := L.continuous.measurable
    have hLs (t : EuclideanSpace ℝ J) (i : Fin (Fintype.card J)) :
        L.symm t i = t (e.symm i) := by
      simp [L, Equiv.piCongrLeft'_apply]
    have hquad (t : EuclideanSpace ℝ J) :
        L.symm t ⬝ᵥ S *ᵥ (L.symm t) = t ⬝ᵥ Q *ᵥ t := by
      simp only [dotProduct, Matrix.mulVec, hLs, S, Matrix.of_apply, a, hc, Q, covMatrix]
      apply Fintype.sum_equiv e.symm
      intro i
      congr 1
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    have hgauss : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (Fintype.card J))) S).map L =
        multivariateGaussian (0 : EuclideanSpace ℝ J) Q := by
      apply Measure.ext_of_charFun
      funext t
      have ht : charFun ((multivariateGaussian 0 S).map L) t =
          charFun (multivariateGaussian 0 S) (L.symm t) := by
        rw [charFun_eq_integral_probChar, charFun_eq_integral_probChar,
          integral_map hL.aemeasurable (by fun_prop)]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp only [L.inner_map_eq_flip]
      have hS : S.PosSemidef := covarianceMatrix_posSemidef a
      have hQ : Q.PosSemidef := covMatrix_posSemidef b C hν.2.1 J
      rw [ht, charFun_multivariateGaussian hS, charFun_multivariateGaussian hQ,
        inner_zero_right, inner_zero_right, hquad]
    have hm : Measurable (fun z i => W (x i) z) :=
      Measurable.of_eval fun i => hW.measurable_coord (x i)
    rw [Measure.map_map (Finset.measurable_restrict J) hm, gaussianProj, ← hgauss,
      Measure.map_map (EuclideanSpace.equiv J ℝ).continuous.measurable hL,
      ← hW.joint_law a, Measure.map_map
        ((EuclideanSpace.equiv J ℝ).continuous.measurable.comp hL) (hW.measurable_joint a)]
    congr 1
    funext z i
    change W (x i) z = (L (WithLp.toLp 2 (fun j => W (a j) z))) i
    simp [L, a, Equiv.piCongrLeft'_apply]
  · exact hν.2.2

end RieszChaos.ProofsB
