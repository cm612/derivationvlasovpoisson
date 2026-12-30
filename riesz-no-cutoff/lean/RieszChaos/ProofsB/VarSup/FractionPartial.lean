module

public import RieszChaos.ProofsB.VarSup.FractionCLT
public import RieszChaos.ProofsB.VarSup.FractionScale

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

/-- A block sum normalized by the full sample size converges to the Gaussian
law scaled by the square root of the limiting block fraction. -/
theorem varSup_fraction_partial {d : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (a : Phase → EuclideanSpace ℝ (Fin d)) (ha : Measurable a) (ha2 : MemLp a 2 μ)
    (hz : (∫ z, a z ∂μ) = 0)
    (S : Matrix (Fin d) (Fin d) ℝ) (hc : ∀ i j, cov[(a · i), (a · j); μ] = S i j)
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop) {p : ℝ}
    (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p)) :
    letI : ∀ n, IsProbabilityMeasure (productMeasure μ n) := fun n =>
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
    Tendsto (fun n => (productMeasure μ (k n)).toProbabilityMeasure.map
      (fun z => (Real.sqrt (N n))⁻¹ • ∑ i, a (z i))) atTop
      (𝓝 ((multivariateGaussian 0 S).toProbabilityMeasure.map
        (fun x => Real.sqrt p • x))) := by
  letI : ∀ n, IsProbabilityMeasure (productMeasure μ n) := fun n =>
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
  let U (m : ℕ) (z : Config m) := (Real.sqrt m)⁻¹ • ∑ i, a (z i)
  let ν (m : ℕ) := (productMeasure μ m).toProbabilityMeasure.map (U m)
  let η := (multivariateGaussian 0 S).toProbabilityMeasure
  have hU (m : ℕ) : Measurable (U m) := by unfold U; fun_prop
  have h : Tendsto ν atTop (𝓝 η) := by
    simpa only [ν, U, Measure.toProbabilityMeasure_map, Measure.map_id, η] using
      (varSup_fraction_clt a ha ha2 hz S hc).tendsto
  refine (varSup_fraction_scale h hN hp).congr' ?_
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  let c := Real.sqrt ((k n : ℝ) / (N n : ℝ))
  have hsmul : Measurable (fun x : EuclideanSpace ℝ (Fin d) => c • x) := by fun_prop
  change ((productMeasure μ (k n)).map (U (k n))).map (fun x => c • x) =
    (productMeasure μ (k n)).map (fun z => (Real.sqrt (N n))⁻¹ • ∑ i, a (z i))
  rw [Measure.map_map hsmul (hU _)]
  congr 1
  funext z
  by_cases hzero : k n = 0
  · have hsum : ∑ i : Fin (k n), a (z i) = 0 := by
      haveI : IsEmpty (Fin (k n)) := Fin.isEmpty_iff.mpr hzero
      exact Finset.sum_of_isEmpty _
    simp [Function.comp_def, U, hsum]
  · have hroot : Real.sqrt (k n) ≠ 0 := by
      exact (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero))).ne'
    have hcoef : c * (Real.sqrt (k n))⁻¹ = (Real.sqrt (N n))⁻¹ := by
      unfold c
      rw [Real.sqrt_div (by positivity), div_eq_mul_inv, mul_comm (Real.sqrt (k n)),
        mul_assoc, mul_inv_cancel₀ hroot, mul_one]
    simp only [Function.comp_apply, U, smul_smul, hcoef]

end RieszChaos.ProofsB
