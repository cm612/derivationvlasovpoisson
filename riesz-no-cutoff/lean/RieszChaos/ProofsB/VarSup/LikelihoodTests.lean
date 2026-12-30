module

public import RieszChaos.Infra.SecondChaos
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

private theorem varSup_likelihood_collapse {E I Ω : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MetricSpace I] [MeasurableSpace I] [BorelSpace I]
    [SecondCountableTopology I] [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {Z : Ω → E} (hZ : AEMeasurable Z ρ) (b : I)
    (F : BoundedContinuousFunction (E × I) ℝ) :
    (∫ p, F p ∂((ρ.map Z).toProbabilityMeasure.prod (diracProba b) :
      ProbabilityMeasure (E × I))) = ∫ z, F (Z z, b) ∂ρ := by
  change (∫ p, F p ∂((ρ.map Z).prod (Measure.dirac b))) = _
  rw [integral_prod F (F.integrable _)]
  simp only [integral_dirac]
  exact integral_map hZ ((F.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)

/-- Weak convergence of the process laws implies convergence of bounded
continuous likelihood tests evaluated at converging deterministic times. -/
theorem varSup_likelihood_tests {I : Type*} [MetricSpace I] [CompactSpace I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → C(I, (Fin 0 → ℝ) × ℝ)}
    {Y : Ω' → C(I, (Fin 0 → ℝ) × ℝ)}
    (h : TendstoInDistribution X atTop Y μ ν)
    (t : ℕ → I) (a : I) (ht : Tendsto t atTop (𝓝 a))
    (g : ℝ → ℝ) (hg : Continuous g) (K : ℝ) (hb : ∀ x, ‖g x‖ ≤ K) :
    Tendsto (fun n => ∫ z, g ((X n z) (t n)).2 ∂μ n) atTop
      (𝓝 (∫ z, g ((Y z) a).2 ∂ν)) := by
  let E := C(I, (Fin 0 → ℝ) × ℝ)
  let : MeasurableSpace I := borel I
  let : BorelSpace I := ⟨rfl⟩
  let P : ℕ → ProbabilityMeasure E := fun n => ((μ n).map (X n)).toProbabilityMeasure
  let P₀ : ProbabilityMeasure E := (ν.map Y).toProbabilityMeasure
  have hP : Tendsto P atTop (𝓝 P₀) := h.tendsto
  have hD : Tendsto (fun n => diracProba (t n)) atTop (𝓝 (diracProba a)) :=
    (continuous_diracProba.tendsto a).comp ht
  have hprod : Tendsto (fun n => (P n).prod (diracProba (t n))) atTop
      (𝓝 (P₀.prod (diracProba a))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (P₀, diracProba a)).comp (hP.prodMk_nhds hD)
  have heval : Continuous (fun p : E × I => (p.1 p.2).2) :=
    continuous_snd.comp ContinuousEval.continuous_eval
  let F : BoundedContinuousFunction (E × I) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hg.comp heval) K
      (fun p => hb (p.1 p.2).2)
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod F
  have heq (n : ℕ) :
      (∫ p, F p ∂(P n).prod (diracProba (t n))) = ∫ z, g ((X n z) (t n)).2 ∂μ n :=
    varSup_likelihood_collapse (h.forall_aemeasurable n) (t n) F
  have heq₀ : (∫ p, F p ∂P₀.prod (diracProba a)) = ∫ z, g ((Y z) a).2 ∂ν :=
    varSup_likelihood_collapse h.aemeasurable_limit a F
  simpa only [heq, heq₀] using htest

end RieszChaos.ProofsB
