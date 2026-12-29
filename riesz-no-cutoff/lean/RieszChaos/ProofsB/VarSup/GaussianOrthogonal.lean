module

public import RieszChaos.Infra.Isonormal
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace ProbabilityTheory

/-- Two families of isonormal coordinates are independent if their indexing
vectors are orthogonal across the two families. -/
theorem varSup_gaussian_orthogonal {H Ω ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}
    (hW : IsonormalProcess μ W) (x : ι → H) (y : κ → H)
    (hxy : ∀ i j, ⟪x i, y j⟫_ℝ = 0) :
    IndepFun (fun z i => W (x i) z) (fun z j => W (y j) z) μ := by
  classical
  let b := Sum.elim x y
  have hEq : (fun i => W (b i)) = Sum.elim (fun i => W (x i)) (fun j => W (y j)) := by
    funext i
    cases i <;> rfl
  have hproc : IsGaussianProcess (fun i => W (b i)) μ := by
    constructor
    intro J
    let e := Fintype.equivFin J
    let a (i : Fin (Fintype.card J)) := b (e.symm i)
    let U (z : Ω) : EuclideanSpace ℝ (Fin (Fintype.card J)) :=
      WithLp.toLp 2 (fun i => W (a i) z)
    have hU : HasGaussianLaw U μ := ⟨(hW.measurable_joint a).aemeasurable, hW.isGaussian_joint a⟩
    let L : EuclideanSpace ℝ (Fin (Fintype.card J)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ J :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
    let R : EuclideanSpace ℝ (Fin (Fintype.card J)) →L[ℝ] (J → ℝ) :=
      (EuclideanSpace.equiv J ℝ).toContinuousLinearMap.comp L.toContinuousLinearMap
    refine (hU.map_of_measurable R R.continuous.measurable).congr (ae_of_all _ fun z => ?_)
    funext i
    change (L (U z)) i = W (b i) z
    simp [L, U, a, Equiv.piCongrLeft'_apply]
  rw [hEq] at hproc
  exact hproc.indepFun_of_covariance_eq_zero
    (fun i => (hW.measurable_coord (x i)).aemeasurable)
    (fun j => (hW.measurable_coord (y j)).aemeasurable)
    (fun i j => (hW.covariance_coord (x i) (y j)).trans (hxy i j))

end RieszChaos.ProofsB
