module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Sequences

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

private theorem varSup_projection_param_integral {E S : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [PseudoMetrizableSpace E]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [PseudoMetrizableSpace S] [MeasurableSingletonClass S]
    (F : BoundedContinuousFunction (E × S) ℝ) :
    Continuous (fun p : ProbabilityMeasure E × S => ∫ v, F (v,p.2) ∂(p.1 : Measure E)) := by
  have hpair : Continuous (fun p : ProbabilityMeasure E × S => p.1.prod (diracProba p.2)) :=
    ProbabilityMeasure.continuous_prod.comp
      (continuous_fst.prodMk (continuous_diracProba.comp continuous_snd))
  have hc :=
    (ProbabilityMeasure.continuous_integral F).comp hpair
  have he (p : ProbabilityMeasure E × S) :
      (∫ w, F w ∂(p.1.prod (diracProba p.2) : ProbabilityMeasure (E × S))) =
        ∫ v, F (v,p.2) ∂(p.1 : Measure E) := by
    change (∫ w, F w ∂(p.1 : Measure E).prod (Measure.dirac p.2)) = _
    rw [integral_prod F (F.integrable _)]
    simp only [integral_dirac]
  simpa only [Function.comp_def, he] using hc

/-- Integration against a varying probability law is continuous jointly with
the translation of the bounded continuous test function. -/
theorem varSup_projection_inner {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (H : BoundedContinuousFunction E ℝ) :
    Continuous (fun p : E × ProbabilityMeasure E =>
      ∫ v, H (p.1+v) ∂(p.2 : Measure E)) := by
  let F : BoundedContinuousFunction (E × E) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun w : E × E => H (w.2+w.1))
      (H.continuous.comp (continuous_snd.add continuous_fst)) ‖H‖ (fun w => H.norm_coe_le_norm _)
  exact (varSup_projection_param_integral F).comp continuous_swap

/-- The integrated positive excess of the retained density depends
continuously on the retained and discarded probability laws. -/
theorem varSup_projection_continuous {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (H : BoundedContinuousFunction E ℝ) :
    Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E =>
      ∫ u, max ((∫ v, H (u+v) ∂(p.2 : Measure E)) - 1) 0 ∂(p.1 : Measure E)) := by
  apply SeqContinuous.continuous
  intro w p hw
  let S := ↥(insert p.2 (range fun n => (w n).2))
  let : Countable S := ((countable_range fun n => (w n).2).insert p.2).to_subtype
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let b : S := ⟨p.2, mem_insert _ _⟩
  let s (n : ℕ) : S := ⟨(w n).2, mem_insert_of_mem _ (mem_range_self n)⟩
  have hs : Tendsto s atTop (𝓝 b) := tendsto_subtype_rng.mpr (continuous_snd.continuousAt.tendsto.comp hw)
  let J (z : E × S) : ℝ := ∫ v, H (z.1+v) ∂((z.2 : ProbabilityMeasure E) : Measure E)
  have hJ : Continuous J :=
    (varSup_projection_inner H).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hJb (z : E × S) : ‖J z‖ ≤ ‖H‖ := by
    have hb : ∀ᵐ v ∂((z.2 : ProbabilityMeasure E) : Measure E), ‖H (z.1+v)‖ ≤ ‖H‖ :=
      ae_of_all _ fun v => H.norm_coe_le_norm _
    simpa only [J, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb
  let F : BoundedContinuousFunction (E × S) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z => max (J z-1) 0)
      ((hJ.sub continuous_const).max continuous_const) ‖H‖ (fun z => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        have hle : J z ≤ ‖H‖ := (le_abs_self (J z)).trans
          (by simpa only [Real.norm_eq_abs] using hJb z)
        exact max_le ((sub_le_self _ zero_le_one).trans hle) (norm_nonneg _))
  exact ((varSup_projection_param_integral F).tendsto (p.1,b)).comp
    ((continuous_fst.continuousAt.tendsto.comp hw).prodMk_nhds hs)

end RieszChaos.ProofsB
