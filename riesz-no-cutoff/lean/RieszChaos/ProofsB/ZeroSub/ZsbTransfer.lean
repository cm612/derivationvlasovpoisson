module

public import RieszChaos.Infra.TV
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Transfer between varying laws, including for events defined by path suprema -/
@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

/-- The exceptional set need not be measurable. Take the measurable hull
for the law on the right before using the TV bound. -/
theorem zsb_outer_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) :
    μ A ≤ ν A + ENNReal.ofReal (tvDistPaper μ ν) := by
  let B := toMeasurable ν A
  have h := (le_abs_self _).trans
    (abs_measureReal_sub_le_tvDistPaper μ ν B (measurableSet_toMeasurable _ _))
  have h' : μ.real B ≤ ν.real B + tvDistPaper μ ν := by linarith
  have H := ENNReal.ofReal_le_ofReal h'
  rw [ENNReal.ofReal_add measureReal_nonneg (tvDistPaper_nonneg _ _),
    measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at H
  exact (measure_mono (subset_toMeasurable ν A) (μ := μ)).trans
    (by simpa only [B, measure_toMeasurable] using H)

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
  {μ ν : (n : ℕ) → Measure (X n)}
  [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]

theorem zsb_outer_transfer (h : Tendsto (fun n => tvDistPaper (μ n) (ν n)) atTop (𝓝 0))
    (A : (n : ℕ) → Set (X n)) (hA : Tendsto (fun n => ν n (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ n (A n)) atTop (𝓝 0) := by
  have ht := hA.add (ENNReal.tendsto_ofReal h)
  rw [ENNReal.ofReal_zero, zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => zsb_outer_le _ _ (A n))

theorem zsb_real_transfer (h : Tendsto (fun n => tvDistPaper (μ n) (ν n)) atTop (𝓝 0))
    (A : (n : ℕ) → Set (X n)) (hm : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0) ↔
    Tendsto (fun n => (ν n).real (A n)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => (μ n).real (A n) - (ν n).real (A n)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
    rw [Real.dist_eq, sub_zero]
    exact abs_measureReal_sub_le_tvDistPaper _ _ _ (hm n)
  constructor
  · intro H
    simpa using H.sub hd
  · intro H
    simpa using hd.add H

/-- Coupling transfer of convergence in distribution for a triangular array. -/
theorem zsb_distribution_transfer {Y Ω : Type*} [MeasurableSpace Y] [MetricSpace Y]
    [BorelSpace Y] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {Z : Ω → Y} {U : (n : ℕ) → X n → Y}
    (h : Tendsto (fun n => tvDistPaper (μ n) (ν n)) atTop (𝓝 0))
    (hm : ∀ n, Measurable (U n)) (H : TendstoInDistribution U atTop Z ν ρ) :
    TendstoInDistribution U atTop Z μ ρ := by
  refine ⟨fun n => (hm n).aemeasurable, H.aemeasurable_limit, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto H.tendsto hA
  change limsup (fun n => (μ n).map (U n) A) atTop ≤ (ρ.map Z) A
  change limsup (fun n => (ν n).map (U n) A) atTop ≤ (ρ.map Z) A at hlim
  simp only [Measure.map_apply (hm _) hA.measurableSet] at hlim ⊢
  have he : Tendsto (fun n => ENNReal.ofReal (tvDistPaper (μ n) (ν n))) atTop (𝓝 0) :=
    by simpa using ENNReal.tendsto_ofReal h
  refine le_trans ?_ hlim
  rw [← ENNReal.limsup_add_of_right_tendsto_zero he (fun n => (ν n) (U n ⁻¹' A))]
  exact limsup_le_limsup (Eventually.of_forall fun n => zsb_outer_le (μ n) (ν n) (U n ⁻¹' A))

#print axioms zsb_outer_le
#print axioms zsb_outer_transfer
#print axioms zsb_real_transfer
#print axioms zsb_distribution_transfer

end RieszChaos.ProofsB
