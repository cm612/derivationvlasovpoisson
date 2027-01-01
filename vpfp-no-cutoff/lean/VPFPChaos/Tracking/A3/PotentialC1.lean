module

public import VPFPChaos.Tracking.A3.Pairing
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# A3 smoothness of the scalar potential

The scalar potential `ζ_g(y) = ∫ x, ⟨kC (x - y), g x⟩ dx` of a smooth compactly
supported field `g` is a convolution of the locally integrable kernel
`t ↦ kC (-t)` with `g`.  Hence it is smooth and its derivative is the corresponding
convolution with `fderiv g`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology Classical ContDiff Convolution

open VPFPChaos.Tracking.Interface

/-- The Coulomb kernel is integrable on every ball around the origin. -/
lemma trkA3_pair_integrableOn_kC_ball_radius (R : ℝ) (_hR : 0 < R) :
    IntegrableOn (kC : Pos → Pos) (ball (0 : Pos) R) (volume : Measure Pos) := by
  refine MeasureTheory.integrableOn_ball_of_norm_le_rpow
    (μ := (volume : Measure Pos)) (f := kC) (C := 1) (α := 2) (r := R) ?_ ?_ ?_ ?_
  · simp
  · have hfr : Module.finrank ℝ Pos = 3 := by simp
    rw [hfr]
    norm_num
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [trkA3_pair_norm_kC]
    norm_num
  · exact (trkA3_pair_measurable_kC.aestronglyMeasurable)

/-- `kC (-·)` is locally integrable. -/
lemma trkA3_pair_locallyIntegrable_kC_neg :
    LocallyIntegrable (fun t : Pos => kC (-t)) (volume : Measure Pos) := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨r, hr⟩ := hk.isBounded.subset_closedBall (0 : Pos)
  have hRpos : 0 < max r 1 + 1 := by
    have := le_max_right r 1
    linarith
  have hsub : k ⊆ ball (0 : Pos) (max r 1 + 1) := by
    intro x hx
    have hx' := hr hx
    simp only [mem_closedBall, dist_zero_right] at hx'
    simp only [mem_ball, dist_zero_right]
    have := le_max_left r 1
    linarith
  have hI : IntegrableOn (fun t : Pos => kC (-t)) (ball (0 : Pos) (max r 1 + 1))
      (volume : Measure Pos) := by
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow
      (μ := (volume : Measure Pos)) (f := fun t : Pos => kC (-t)) (C := 1) (α := 2)
      (r := max r 1 + 1) ?_ ?_ ?_ ?_
    · simp
    · have hfr : Module.finrank ℝ Pos = 3 := by simp
      rw [hfr]
      norm_num
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [trkA3_pair_norm_kC, norm_neg]
      norm_num
    · exact (trkA3_pair_measurable_kC.comp measurable_neg).aestronglyMeasurable
  exact hI.mono_set hsub

/-- The scalar potential is the convolution `(t ↦ kC (-t)) ⋆ g`. -/
lemma trkA3_potential_eq_convolution (g : Pos → Pos) :
    trkA3_potential g =
      (fun t : Pos => kC (-t)) ⋆[innerSL ℝ, (volume : Measure Pos)] g := by
  funext y
  have htrans : ∫ x : Pos, inner ℝ (kC (x - y)) (g x) =
      ∫ t : Pos, inner ℝ (kC ((y - t) - y)) (g (y - t)) := by
    have hme : MeasurableEmbedding (fun t : Pos => y - t) :=
      (measurableEmbedding_addLeft y).comp measurableEmbedding_neg
    have hmp : MeasurePreserving (fun t : Pos => y - t) (volume : Measure Pos)
        (volume : Measure Pos) :=
      (volume : Measure Pos).measurePreserving_sub_left y
    exact (hmp.integral_comp hme (fun x : Pos => inner ℝ (kC (x - y)) (g x))).symm
  rw [trkA3_potential, htrans, convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change inner ℝ (kC ((y - t) - y)) (g (y - t)) = (innerSL ℝ (kC (-t))) (g (y - t))
  have hsub : (y - t) - y = -t := by abel
  rw [hsub, innerSL_apply_apply]

/-- The scalar potential of a smooth compactly supported field is smooth. -/
lemma trkA3_potential_contDiff {g : Pos → Pos} (hg : ContDiff ℝ ∞ g)
    (hgsupp : HasCompactSupport g) : ContDiff ℝ ∞ (trkA3_potential g) := by
  rw [trkA3_potential_eq_convolution]
  exact hgsupp.contDiff_convolution_right (innerSL ℝ) trkA3_pair_locallyIntegrable_kC_neg hg

/-- Differentiability of the scalar potential with the derivative as a convolution. -/
lemma trkA3_potential_hasFDerivAt {g : Pos → Pos} (hg : ContDiff ℝ ∞ g)
    (hgsupp : HasCompactSupport g) (y : Pos) :
    HasFDerivAt (trkA3_potential g)
      (((fun t : Pos => kC (-t)) ⋆[ContinuousLinearMap.precompR Pos (innerSL ℝ),
        (volume : Measure Pos)] (fderiv ℝ g)) y) y := by
  rw [trkA3_potential_eq_convolution]
  exact hgsupp.hasFDerivAt_convolution_right (innerSL ℝ) trkA3_pair_locallyIntegrable_kC_neg
    (hg.of_le (by simp)) y

end VPFPChaos.Tracking.A3
