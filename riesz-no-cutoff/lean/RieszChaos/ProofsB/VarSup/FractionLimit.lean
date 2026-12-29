module

public import RieszChaos.ProofsB.VarSup.FractionPartial
public import RieszChaos.ProofsB.VarSup.ProjectionContinuous

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

/-- For retained and discarded blocks, the integrated positive excess converges
to the excess computed with the two scaled Gaussian laws. -/
theorem varSup_fraction_limit {d : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (a : Phase → EuclideanSpace ℝ (Fin d)) (ha : Measurable a) (ha2 : MemLp a 2 μ)
    (hz : (∫ z, a z ∂μ) = 0)
    (S : Matrix (Fin d) (Fin d) ℝ) (hc : ∀ i j, cov[(a · i), (a · j); μ] = S i j)
    {N k : ℕ → ℕ} (hN : Tendsto N atTop atTop) {p : ℝ}
    (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p))
    (hk : ∀ n, k n ≤ N n) (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    letI : ∀ n, IsProbabilityMeasure (productMeasure μ n) := fun n =>
      inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
    let M (n l : ℕ) := (productMeasure μ l).toProbabilityMeasure.map
      (fun z => (Real.sqrt (N n))⁻¹ • ∑ i, a (z i))
    let G (r : ℝ) := (multivariateGaussian 0 S).toProbabilityMeasure.map
      (fun x => Real.sqrt r • x)
    let J (ρ η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :=
      ∫ u, max ((∫ v, H (u + v) ∂(η : Measure _)) - 1) 0 ∂(ρ : Measure _)
    Tendsto (fun n => J (M n (k n)) (M n (N n - k n))) atTop
      (𝓝 (J (G p) (G (1 - p)))) := by
  have hcomp : Tendsto (fun n => ((N n - k n : ℕ) : ℝ) / (N n : ℝ)) atTop (𝓝 (1 - p)) := by
    refine (tendsto_const_nhds.sub hp).congr' ?_
    filter_upwards [(tendsto_atTop.mp hN) 1] with n hn
    have hn' : (N n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp hn))
    rw [Nat.cast_sub (hk n), sub_div, div_self hn']
  have hret := varSup_fraction_partial a ha ha2 hz S hc hN hp
  have hdis := varSup_fraction_partial a ha ha2 hz S hc hN (k := fun n => N n - k n) hcomp
  exact (varSup_projection_continuous H).continuousAt.tendsto.comp (hret.prodMk_nhds hdis)

/-- The Gaussian excess is continuous in the fraction, including when one of
the scaled laws collapses to a Dirac mass. -/
theorem varSup_fraction_gaussian_limit {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {N k : ℕ → ℕ} {p : ℝ}
    (hp : Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 p))
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    let G (r : ℝ) := (multivariateGaussian 0 S).toProbabilityMeasure.map
      (fun x => Real.sqrt r • x)
    let J (ρ η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :=
      ∫ u, max ((∫ v, H (u + v) ∂(η : Measure _)) - 1) 0 ∂(ρ : Measure _)
    Tendsto (fun n => J (G ((k n : ℝ) / (N n : ℝ))) (G (1 - (k n : ℝ) / (N n : ℝ)))) atTop
      (𝓝 (J (G p) (G (1 - p)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let γ : ProbabilityMeasure E := (multivariateGaussian 0 S).toProbabilityMeasure
  let L (x : ℝ × E) : E := Real.sqrt x.1 • x.2
  have hL : Continuous L := by unfold L; fun_prop
  have hmap (r : ℝ) : ((diracProba r).prod γ).map L =
      γ.map (fun x => Real.sqrt r • x) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Measure.dirac r).prod γ.toMeasure).map L =
      γ.toMeasure.map (fun x => Real.sqrt r • x)
    rw [Measure.dirac_prod, Measure.map_map hL.measurable (by fun_prop)]
    rfl
  have hG : Continuous (fun r : ℝ => γ.map (fun x => Real.sqrt r • x)) := by
    simpa only [Function.comp_def, hmap] using (ProbabilityMeasure.continuous_map hL).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk (continuous_const (y := γ))))
  have hret := hG.continuousAt.tendsto.comp hp
  have hdis := hG.continuousAt.tendsto.comp (tendsto_const_nhds.sub hp : Tendsto
    (fun n => 1 - (k n : ℝ) / (N n : ℝ)) atTop (𝓝 (1 - p)))
  exact (varSup_projection_continuous H).continuousAt.tendsto.comp (hret.prodMk_nhds hdis)

end RieszChaos.ProofsB
