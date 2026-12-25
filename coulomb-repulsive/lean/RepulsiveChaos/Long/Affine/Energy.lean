module
public import RepulsiveChaos.Long.Affine.Overlap
public import RepulsiveChaos.Fast.Metric

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- AC4: the metric energy is nonnegative for a convex Lipschitz test, since every summand is a
second-order form of a convex smooth soft-maximum. -/
theorem metricEnergy_nonneg {d : ℕ} (hd : 1 ≤ d) (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (ctr z h : Space d) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) :
    0 ≤ metricEnergy φ ctr R κ z h := by
  unfold metricEnergy
  apply Finset.sum_nonneg
  intro j _
  have hu : 0 < (2:ℝ)^j * κ := mul_pos (pow_pos (by norm_num) j) hκ
  obtain ⟨hadm, -⟩ := softmax_test_facts hd φ hφ ctr R ((2:ℝ)^j*κ) hR hu
  exact quad_nonneg_of_convex hadm.1.1 hadm.2.1 z h

end RepulsiveChaos
