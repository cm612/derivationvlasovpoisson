module

public import VPFPChaos.Infra.Wiener.Modification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Existence of Wiener measures

* `exists_brownian`: a probability measure on `C(ℝ≥0, ℝ)` under which the evaluation process is a
  Brownian motion (all paths continuous, finite-dimensional laws of `projectiveFamily`).
  It is the law of the continuous modification `Zc` of the Kolmogorov process.
* `exists_wiener`: a probability measure on `C(ℝ≥0, EuclideanSpace ℝ (Fin 3))` whose three
  coordinate processes are independent Brownian motions. It is the image of the product of three
  independent copies of the law of `exists_brownian` under the stacking map.
-/

@[expose] public section

namespace VPFPChaos.Wiener

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Brownian motion with continuous paths exists.** -/
theorem exists_brownian : ∃ μ : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure μ ∧
    IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) μ := by
  obtain ⟨P, hP, hX⟩ := exists_prebrownian
  refine ⟨P.map Zc, inferInstance, ?_⟩
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, ae_of_all _ fun w => w.continuous⟩
  · exact ((Finset.measurable_restrict I).comp
      (measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t)).aemeasurable
  · have hF : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
      (Finset.measurable_restrict I).comp (measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t)
    rw [Measure.map_map hF measurable_Zc]
    have hae : ((fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) ∘ Zc) =ᵐ[P]
        (fun ω : ℝ≥0 → ℝ => I.restrict (fun t => ω t)) := by
      filter_upwards [ae_all_iff.2 (fun i : I => ae_Zc_eq hX (i : ℝ≥0))] with ω hω
      funext i
      exact hω i
    rw [Measure.map_congr hae]
    exact (hX.hasLaw I).map_eq

/-- The stacking map: three paths with values in `ℝ` give a path with values in `ℝ³`. -/
noncomputable def stack3 (w : Fin 3 → C(ℝ≥0, ℝ)) : C(ℝ≥0, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun t => WithLp.toLp 2 (fun i => w i t),
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => (w i).continuous)⟩

lemma measurable_stack3 : Measurable stack3 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i => (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

/-- The `i`-th coordinate of a path with values in `ℝ³`, as a path with real values. -/
lemma measurable_coord (i : Fin 3) :
    Measurable (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3)) => fun t : ℝ≥0 => w t i) :=
  measurable_pi_iff.2 fun t =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable.comp
      (ContinuousMap.measurable_eval t)

lemma measurable_evalPath : Measurable (fun c : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => c t) :=
  measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t

/-- The coordinate marginal of the stacked law is the law of a single coordinate. -/
lemma marginal_stack3 {μ : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure μ] (i : Fin 3) :
    ((Measure.pi fun _ : Fin 3 => μ).map stack3).map
      (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3)) => fun t : ℝ≥0 => w t i) =
      μ.map (fun c : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => c t) := by
  rw [Measure.map_map (measurable_coord i) measurable_stack3]
  have hcomp : (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3)) => fun t : ℝ≥0 => w t i) ∘ stack3 =
      (fun c : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => c t) ∘ Function.eval i := rfl
  rw [hcomp, ← Measure.map_map measurable_evalPath (measurable_pi_apply i)]
  rw [(measurePreserving_eval (fun _ : Fin 3 => μ) i).map_eq]

/-- Each coordinate of the stacked law is a Brownian motion. -/
lemma isBrownianReal_coord {μ : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure μ]
    (hB : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t) μ) (i : Fin 3) :
    IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3))) => w t i)
      ((Measure.pi fun _ : Fin 3 => μ).map stack3) := by
  refine ⟨⟨fun I => ⟨?_, ?_⟩⟩, ae_of_all _ fun w => ?_⟩
  · exact ((Finset.measurable_restrict I).comp (measurable_coord i)).aemeasurable
  · have hI : Measurable (fun f : ℝ≥0 → ℝ => I.restrict f) := Finset.measurable_restrict I
    show ((Measure.pi fun _ : Fin 3 => μ).map stack3).map
      ((fun f : ℝ≥0 → ℝ => I.restrict f) ∘ (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3)) =>
        fun t : ℝ≥0 => w t i)) = BrownianReal.projectiveFamily I
    rw [← Measure.map_map hI (measurable_coord i), marginal_stack3 i]
    rw [Measure.map_map hI measurable_evalPath]
    exact hB.toIsPreBrownianReal.hasLaw I |>.map_eq
  · exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp w.continuous

/-- **Three independent Brownian coordinates exist.** -/
theorem exists_wiener : ∃ W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 3)), IsProbabilityMeasure W ∧
    (∀ i, IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3))) => w t i) W) ∧
    iIndepFun (fun (i : Fin 3) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3))) (t : ℝ≥0) => w t i) W := by
  obtain ⟨μ, hμ, hB⟩ := exists_brownian
  have := hμ
  refine ⟨(Measure.pi fun _ : Fin 3 => μ).map stack3,
    inferInstance,
    fun i => isBrownianReal_coord hB i, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_coord i).aemeasurable)]
  have hG : Measurable (fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3))) (i : Fin 3) =>
      fun t : ℝ≥0 => w t i) :=
    measurable_pi_iff.2 fun i => measurable_coord i
  rw [Measure.map_map hG measurable_stack3]
  have hcomp : (fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin 3))) (i : Fin 3) => fun t : ℝ≥0 => w t i) ∘
      stack3 = fun (x : Fin 3 → C(ℝ≥0, ℝ)) (i : Fin 3) =>
        (fun c : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => c t) (x i) := rfl
  rw [hcomp, Measure.pi_map_pi (fun _ => measurable_evalPath.aemeasurable)]
  simp only [marginal_stack3]

end VPFPChaos.Wiener
