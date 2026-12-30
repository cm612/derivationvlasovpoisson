module

public import RieszChaos.ProofsB.VarSup.LaplaceScalar
public import RieszChaos.ProofsB.VarSup.LaplaceIndep

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The Laplace transform of a finite second-chaos sum factors over its independent
Gaussian coordinates. -/
theorem varSup_laplace_finite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (p : ℝ) (hp : ∀ i, 0 < 1 + p * res.lam i) (F : Finset res.ι) :
    Integrable (fun z => Real.exp (-(1 / 2) * p * partialSecondChaos res W F z)) μ ∧
      (∫ z, Real.exp (-(1 / 2) * p * partialSecondChaos res W F z) ∂μ) =
        Real.exp ((1 / 2) * ∑ i ∈ F, (p * res.lam i - Real.log (1 + p * res.lam i))) := by
  classical
  let g (i : res.ι) (x : ℝ) := Real.exp (-(1 / 2) * (p * res.lam i) * (x ^ 2 - 1))
  let Y (i : res.ι) := g i ∘ W (res.b i)
  have hgm (i : res.ι) : Measurable (g i) := by unfold g; fun_prop
  have hYm (i : res.ι) : Measurable (Y i) := (hgm i).comp (hW.measurable_coord (res.b i))
  have hInd : iIndepFun Y μ := (varSup_laplace_indep hW res.b.orthonormal).comp g hgm
  have hscalar (i : res.ι) := varSup_laplace_scalar (p * res.lam i) (hp i)
  have hlaw (i : res.ι) : μ.map (W (res.b i)) = gaussianReal 0 1 :=
    map_coord_eq_gaussianReal hW (res.b.orthonormal.norm_eq_one i)
  have hYi (i : res.ι) : Integrable (Y i) μ := by
    have h : Integrable (g i) (μ.map (W (res.b i))) := by rw [hlaw]; exact (hscalar i).1
    exact h.comp_measurable (hW.measurable_coord (res.b i))
  have hYval (i : res.ι) :
      (∫ z, Y i z ∂μ) = Real.exp ((1 / 2) * (p * res.lam i - Real.log (1 + p * res.lam i))) := by
    change (∫ z, g i (W (res.b i) z) ∂μ) = _
    rw [← integral_map (hW.measurable_coord (res.b i)).aemeasurable (hgm i).aestronglyMeasurable,
      hlaw]
    exact (hscalar i).2
  have hprod (s : Finset res.ι) : Integrable (∏ i ∈ s, Y i) μ ∧
      (∫ z, (∏ i ∈ s, Y i) z ∂μ) = ∏ i ∈ s, ∫ z, Y i z ∂μ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨integrable_const (1 : ℝ), by simp⟩
    | insert i s hi ih =>
      have h := (hInd.indepFun_finsetProd_of_notMem hYm hi).symm
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact ⟨h.integrable_mul (hYi i) ih.1,
        (h.integral_mul_eq_mul_integral (hYi i).aestronglyMeasurable
          ih.1.aestronglyMeasurable).trans (congrArg _ ih.2)⟩
  have hfun : (fun z => Real.exp (-(1 / 2) * p * partialSecondChaos res W F z)) =
      ∏ i ∈ F, Y i := by
    funext z
    rw [partialSecondChaos_apply, Finset.mul_sum, Real.exp_sum, Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro i _
    unfold Y g
    dsimp only [Function.comp_apply]
    congr 1
    ring
  rw [hfun]
  refine ⟨(hprod F).1, ?_⟩
  rw [(hprod F).2, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_congr rfl (fun i _ => hYval i)

end RieszChaos.ProofsB
