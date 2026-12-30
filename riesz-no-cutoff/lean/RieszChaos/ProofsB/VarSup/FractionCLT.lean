module

public import RieszChaos.Setting.Measures
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

namespace RieszChaos.ProofsB

/-- Normalized sums under the finite product laws obey the multivariate CLT. -/
theorem varSup_fraction_clt {d : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (a : Phase → EuclideanSpace ℝ (Fin d)) (ha : Measurable a) (ha2 : MemLp a 2 μ)
    (hz : (∫ z, a z ∂μ) = 0)
    (S : Matrix (Fin d) (Fin d) ℝ) (hc : ∀ i j, cov[(a · i), (a · j); μ] = S i j) :
    letI : ∀ n, IsProbabilityMeasure (productMeasure μ n) := fun n =>
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
    TendstoInDistribution
      (fun (n : ℕ) (z : Config n) => (Real.sqrt n)⁻¹ • ∑ i, a (z i)) atTop id
      (fun n => productMeasure μ n) (multivariateGaussian 0 S) := by
  have : ∀ n, IsProbabilityMeasure (productMeasure μ n) := fun n =>
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => μ)))
  let X (i : ℕ) (z : ℕ → Phase) := a (z i)
  have heval (i : ℕ) : MeasurePreserving (fun z : ℕ → Phase => z i) P μ :=
    measurePreserving_eval_infinitePi _ i
  have hm (i : ℕ) : Measurable (X i) := ha.comp (measurable_pi_apply i)
  have hmap (i : ℕ) : P.map (X i) = μ.map a := by
    change P.map (a ∘ (fun z : ℕ → Phase => z i)) = _
    rw [← Measure.map_map ha (heval i).measurable, (heval i).map_eq]
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hindep : iIndepFun X P := iIndepFun_infinitePi (fun _ => ha)
  have hmean : (∫ z, X 0 z ∂P) = 0 := by
    rw [← hz, ← (heval 0).map_eq, integral_map (heval 0).measurable.aemeasurable]
    exact ha.aestronglyMeasurable
  have hcov (i j : Fin d) : cov[(X 0 · i), (X 0 · j); P] = S i j := by
    rw [← hc i j, ← (heval 0).map_eq]
    have hcoord (k : Fin d) : Measurable (fun z : Phase => a z k) := by fun_prop
    exact (covariance_map_fun (hcoord i).aestronglyMeasurable
      (hcoord j).aestronglyMeasurable (heval 0).measurable.aemeasurable).symm
  have hCLT := tendstoInDistribution_inv_sqrt_smul_sum (Y := id)
    (HasLaw.id (μ := multivariateGaussian 0 S)) hmean hcov
    (ha2.comp_measurePreserving (heval 0)) hindep hident
  let U (n : ℕ) (z : Config n) := (Real.sqrt n)⁻¹ • ∑ i, a (z i)
  have hU (n : ℕ) : Measurable (U n) := by
    dsimp [U]
    fun_prop
  have hprefix (n : ℕ) : MeasurePreserving (fun z : ℕ → Phase => fun i : Fin n => z i) P
      (productMeasure μ n) := by
    let I := Finset.range n
    let e : Fin n ≃ I :=
      ⟨fun i => ⟨i, Finset.mem_range.mpr i.isLt⟩,
        fun i => ⟨i, Finset.mem_range.mp i.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    have hr : MeasurePreserving I.restrict P (Measure.pi (fun _ : I => μ)) :=
      ⟨Finset.measurable_restrict I, Measure.infinitePi_map_restrict _⟩
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e.symm).comp hr
  have hlaw (n : ℕ) : (productMeasure μ n).map (U n) =
      P.map (fun z => (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i z) := by
    rw [← (hprefix n).map_eq, Measure.map_map (hU n) (hprefix n).measurable]
    congr 1
    funext z
    exact congrArg (fun w : EuclideanSpace ℝ (Fin d) => (Real.sqrt n)⁻¹ • w)
      (Fin.sum_univ_eq_sum_range (fun i : ℕ => a (z i)) n)
  refine ⟨fun n => (hU n).aemeasurable, measurable_id.aemeasurable, ?_⟩
  change Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (fun n => ((productMeasure μ n).map (U n)).toProbabilityMeasure) atTop
    (𝓝 ((multivariateGaussian 0 S).map id).toProbabilityMeasure)
  simpa only [hlaw] using hCLT.tendsto

end RieszChaos.ProofsB
