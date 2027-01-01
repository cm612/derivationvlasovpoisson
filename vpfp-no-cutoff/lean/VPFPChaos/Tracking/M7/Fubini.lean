module

public import VPFPChaos.Tracking.M7.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Block L (m7): the cube--ball integral lower bound

From the close-pair lower bound on `trkL_cube R` we deduce that the average over centres
`x` in the cube of `μ (closedBall x r)` is at least `(1 / (500 R³)) r³`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **Cube--ball integral lower bound.** -/
theorem trkM7_cube_ball_integral_lower {μ : Measure Pos} [IsProbabilityMeasure μ]
    {R r : ℝ} (hR : 1 ≤ R) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcube : ENNReal.ofReal (1 / 2) ≤ μ (trkL_cube R))
    (hpair : ENNReal.ofReal ((1 / (500 * R ^ 3)) * r ^ 3) ≤
      (μ.prod μ) {p : Pos × Pos | p.1 ∈ trkL_cube R ∧ p.2 ∈ trkL_cube R ∧
        ‖p.1 - p.2‖ ≤ r}) :
    ENNReal.ofReal ((1 / (500 * R ^ 3)) * r ^ 3) ≤
      ∫⁻ x in trkL_cube R, μ (Metric.closedBall x r) ∂μ := by
  set S0 : Set (Pos × Pos) :=
    {p : Pos × Pos | p.1 ∈ trkL_cube R ∧ p.2 ∈ trkL_cube R ∧ ‖p.1 - p.2‖ ≤ r} with hS0
  set S1 : Set (Pos × Pos) :=
    {p : Pos × Pos | p.1 ∈ trkL_cube R ∧ p.2 ∈ Metric.closedBall p.1 r} with hS1
  have hsub : S0 ⊆ S1 := by
    rintro p ⟨h1, h2, hd⟩
    refine ⟨h1, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hd
  have hS1meas : MeasurableSet S1 := by
    have hmap : Continuous fun p : Pos × Pos => (p.1, p.2 - p.1) :=
      continuous_fst.prodMk (continuous_snd.sub continuous_fst)
    have hclosed : IsClosed {q : Pos × Pos | q.2 ∈ Metric.closedBall (0 : Pos) r} :=
      (Metric.isClosed_closedBall (x := (0 : Pos)) (ε := r)).preimage continuous_snd
    have hset : S1 = {p : Pos × Pos | p.1 ∈ trkL_cube R} ∩
        (fun p : Pos × Pos => (p.1, p.2 - p.1)) ⁻¹'
          {q : Pos × Pos | q.2 ∈ Metric.closedBall (0 : Pos) r} := by
      ext p
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at h2
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using h2
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using h2
    rw [hset]
    exact ((trkL_cube_measurable R).preimage continuous_fst.measurable).inter
      (hclosed.measurableSet.preimage hmap.measurable)
  have hstep : (μ.prod μ) S0 ≤ (μ.prod μ) S1 := measure_mono hsub
  have hprod_apply : (μ.prod μ) S1 = ∫⁻ x, μ (Prod.mk x ⁻¹' S1) ∂μ :=
    Measure.prod_apply hS1meas
  have hslice : ∀ x : Pos, μ (Prod.mk x ⁻¹' S1)
      = (trkL_cube R).indicator (fun x : Pos => μ (Metric.closedBall x r)) x := by
    intro x
    by_cases hx : x ∈ trkL_cube R
    · have hset : Prod.mk x ⁻¹' S1 = Metric.closedBall x r := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS1, true_and, hx]
      rw [hset]
      simp [Set.indicator, hx]
    · have hset : Prod.mk x ⁻¹' S1 = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS1, hx, false_and, Set.mem_empty_iff_false]
      rw [hset]
      simp [Set.indicator, hx]
  have hlin : ∫⁻ x, μ (Prod.mk x ⁻¹' S1) ∂μ
      = ∫⁻ x in trkL_cube R, μ (Metric.closedBall x r) ∂μ := by
    simp_rw [hslice]
    exact lintegral_indicator (trkL_cube_measurable R) _
  calc ENNReal.ofReal ((1 / (500 * R ^ 3)) * r ^ 3)
      ≤ (μ.prod μ) S0 := hpair
    _ ≤ (μ.prod μ) S1 := hstep
    _ = ∫⁻ x, μ (Prod.mk x ⁻¹' S1) ∂μ := hprod_apply
    _ = ∫⁻ x in trkL_cube R, μ (Metric.closedBall x r) ∂μ := hlin

end VPFPChaos.Tracking.M7
