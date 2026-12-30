module

public import RieszChaos.Infra.SecondChaos

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory ProbabilityTheory

/-- Isonormal coordinates indexed by an orthonormal family are jointly independent. -/
theorem varSup_laplace_indep
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {ι : Type*} {b : ι → H} (hb : Orthonormal ℝ b) :
    iIndepFun (fun i => W (b i)) μ := by
  classical
  refine iIndepFun_iff_finset.mpr fun s => ?_
  let e := Fintype.equivFin s
  let a (i : Fin (Fintype.card s)) := b (e.symm i)
  have hG : HasGaussianLaw (fun ω i => W (a i) ω) μ := by
    refine ⟨(Measurable.of_eval fun i => hW.measurable_coord (a i)).aemeasurable, ?_⟩
    rw [hW.joint_law_pi a]
    let L : EuclideanSpace ℝ (Fin (Fintype.card s)) →L[ℝ] (Fin (Fintype.card s) → ℝ) :=
      (EuclideanSpace.equiv _ ℝ).toContinuousLinearMap
    exact isGaussian_map_of_measurable (L := L) L.continuous.measurable
  have hInd := hG.iIndepFun_of_covariance_eq_zero (fun i j hij => by
    rw [hW.covariance_coord]
    exact (orthonormal_iff_ite.mp hb _ _).trans
      (ite_eq_right (fun h => hij (e.symm.injective (Subtype.ext h)))))
  change iIndepFun (fun i : s => W (b i)) μ
  simpa [a, Function.comp_def] using hInd.precomp e.injective

end RieszChaos.ProofsB
