module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

private theorem varSup_projection_moving_collapse {E I Ω : Type*} [TopologicalSpace E]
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

/-- Weak convergence of a path law gives convergence of bounded continuous
tests involving two evaluations at converging deterministic times. -/
theorem varSup_projection_moving {d : ℕ} {I : Type*} [MetricSpace I] [CompactSpace I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → C(I, (Fin d → ℝ) × ℝ)}
    {Y : Ω' → C(I, (Fin d → ℝ) × ℝ)}
    (h : TendstoInDistribution X atTop Y μ ν)
    (s t : ℕ → I) (a b : I) (hs : Tendsto s atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 b))
    (g : ℝ → ℝ → (Fin d → ℝ) → ℝ)
    (hg : Continuous (fun p : ℝ × ℝ × (Fin d → ℝ) => g p.1 p.2.1 p.2.2))
    (K : ℝ) (hb : ∀ x y z, ‖g x y z‖ ≤ K) :
    Tendsto
      (fun n => ∫ z, g ((X n z) (s n)).2 ((X n z) (t n)).2 ((X n z) (t n)).1 ∂μ n)
      atTop (𝓝 (∫ z, g ((Y z) a).2 ((Y z) b).2 ((Y z) b).1 ∂ν)) := by
  let E := C(I, (Fin d → ℝ) × ℝ)
  let : MeasurableSpace I := borel I
  let : BorelSpace I := ⟨rfl⟩
  let P : ℕ → ProbabilityMeasure E := fun n => ((μ n).map (X n)).toProbabilityMeasure
  let P₀ : ProbabilityMeasure E := (ν.map Y).toProbabilityMeasure
  have hP : Tendsto P atTop (𝓝 P₀) := h.tendsto
  have hD : Tendsto (fun n => diracProba (s n,t n)) atTop (𝓝 (diracProba (a,b))) :=
    (continuous_diracProba.tendsto (a,b)).comp (hs.prodMk_nhds ht)
  have hprod : Tendsto (fun n => (P n).prod (diracProba (s n,t n))) atTop
      (𝓝 (P₀.prod (diracProba (a,b)))) :=
    (ProbabilityMeasure.continuous_prod.tendsto (P₀, diracProba (a,b))).comp (hP.prodMk_nhds hD)
  have hevalS : Continuous (fun p : E × I × I => p.1 p.2.1) :=
    ContinuousEval.continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst)
  have hevalT : Continuous (fun p : E × I × I => p.1 p.2.2) :=
    ContinuousEval.continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)
  have heval : Continuous (fun p : E × I × I => ((p.1 p.2.1).2, (p.1 p.2.2).2, (p.1 p.2.2).1)) :=
    hevalS.snd.prodMk (hevalT.snd.prodMk hevalT.fst)
  let F : BoundedContinuousFunction (E × I × I) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hg.comp heval) K
      (fun p => hb (p.1 p.2.1).2 (p.1 p.2.2).2 (p.1 p.2.2).1)
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod F
  have heq (n : ℕ) :
      (∫ p, F p ∂(P n).prod (diracProba (s n,t n))) =
        ∫ z, g ((X n z) (s n)).2 ((X n z) (t n)).2 ((X n z) (t n)).1 ∂μ n :=
    varSup_projection_moving_collapse (h.forall_aemeasurable n) (s n,t n) F
  have heq₀ : (∫ p, F p ∂P₀.prod (diracProba (a,b))) =
      ∫ z, g ((Y z) a).2 ((Y z) b).2 ((Y z) b).1 ∂ν :=
    varSup_projection_moving_collapse h.aemeasurable_limit (a,b) F
  simpa only [heq, heq₀] using htest

end RieszChaos.ProofsB
