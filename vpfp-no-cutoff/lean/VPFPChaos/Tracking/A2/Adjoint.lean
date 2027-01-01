module

public import VPFPChaos.Tracking.A2.Symmetry
public import VPFPChaos.Tracking.A2.L2Measurable

/-!
# A2: self-adjointness of the mollified second Riesz transform

For smooth compactly supported vector fields `Q, G`, the kernel symmetry and evenness
of `DK_a` imply that `DK_a *` is symmetric in the `L²` pairing:
`∫ ⟪DK_a * Q, G⟫ = ∫ ⟪Q, DK_a * G⟫`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

private lemma trkA2_DKernel_swap_inner {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (w : Pos) (G Q : Pos) :
    inner ℝ G (trkA2_DKernel φ a w Q) =
      inner ℝ Q (trkA2_DKernel φ a (-w) G) := by
  rw [trkA2_DKernel_even hφ ha w G]
  rw [real_inner_comm (trkA2_DKernel φ a w Q) G]
  rw [trkA2_DKernel_symm hφ ha w Q G]
  exact (real_inner_comm (trkA2_DKernel φ a w G) Q).symm

/-- Symmetry of the regularised second Riesz transform on smooth compactly supported
vector fields. -/
theorem trkA2_selfAdjoint_pairing {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q G : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (hG : ContDiff ℝ 1 G) (hGs : HasCompactSupport G) :
    ∫ y : Pos, inner ℝ (trkA2_DKQ φ a Q y) (G y) =
      ∫ z : Pos, inner ℝ (Q z) (trkA2_DKQ φ a G z) := by
  have hQmeas : Measurable Q := hQ.continuous.measurable
  have hGmeas : Measurable G := hG.continuous.measurable
  have hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_integrable_norm_sq_of_cont_compact hQ.continuous hQs
  have hG2 : Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_integrable_norm_sq_of_cont_compact hG.continuous hGs
  let f : Pos → Pos → ℝ := fun y z =>
    inner ℝ (G y) (trkA2_DKernelCLM φ a (y - z) (Q z))
  have hcont : Continuous (Function.uncurry f) := by
    have hKcont : Continuous (fun p : Pos × Pos => trkA2_DKernelCLM φ a (p.1 - p.2)) :=
      (trkA2_DKernelCLM_continuous hφ ha).comp (continuous_fst.sub continuous_snd)
    have hQcont : Continuous (fun p : Pos × Pos => Q p.2) := hQ.continuous.comp continuous_snd
    have hGcont : Continuous (fun p : Pos × Pos => G p.1) := hG.continuous.comp continuous_fst
    have hvec : Continuous (fun p : Pos × Pos =>
        trkA2_DKernelCLM φ a (p.1 - p.2) (Q p.2)) := hKcont.clm_apply hQcont
    change Continuous (fun p : Pos × Pos =>
      inner ℝ (G p.1) (trkA2_DKernelCLM φ a (p.1 - p.2) (Q p.2)))
    exact hGcont.inner hvec
  have hcs : HasCompactSupport (Function.uncurry f) := by
    refine HasCompactSupport.of_support_subset_isCompact (hGs.isCompact.prod hQs.isCompact) ?_
    intro p hp
    rw [Function.mem_support] at hp
    constructor
    · by_contra hnot
      have hGp : G p.1 = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hp (by simp [Function.uncurry, f, hGp])
    · by_contra hnot
      have hQp : Q p.2 = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hp (by simp [Function.uncurry, f, hQp])
  have hswap := MeasureTheory.integral_integral_swap_of_hasCompactSupport
    (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos)) hcont hcs
  have hLHS : ∀ y : Pos,
      inner ℝ (trkA2_DKQ φ a Q y) (G y) = ∫ z : Pos, f y z := by
    intro y
    have hint := trkA2_DKQ_integrand_integrable hφ ha hQmeas hQ2 y
    have hcomm := (innerSL ℝ (G y)).integral_comp_comm
      (φ := fun z : Pos => trkA2_DKernelCLM φ a (y - z) (Q z)) hint
    rw [real_inner_comm (G y) (trkA2_DKQ φ a Q y)]
    rw [← innerSL_apply_apply ℝ (G y) (trkA2_DKQ φ a Q y)]
    rw [trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q) y]
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp [f, innerSL_apply_apply]
  have hpt : ∀ y z : Pos, f y z =
      inner ℝ (Q z) (trkA2_DKernelCLM φ a (z - y) (G y)) := by
    intro y z
    have h1 : trkA2_DKernelCLM φ a (y - z) (Q z) =
        trkA2_DKernel φ a (y - z) (Q z) :=
      (trkA2_DKernel_eq_fderiv hφ ha (y - z) (Q z)).symm
    have h2 : trkA2_DKernelCLM φ a (z - y) (G y) =
        trkA2_DKernel φ a (z - y) (G y) :=
      (trkA2_DKernel_eq_fderiv hφ ha (z - y) (G y)).symm
    simp only [f, h1, h2]
    have hw : z - y = -(y - z) := by abel
    rw [hw]
    exact trkA2_DKernel_swap_inner hφ ha (y - z) (G y) (Q z)
  have hRHS : ∀ z : Pos,
      inner ℝ (Q z) (trkA2_DKQ φ a G z) = ∫ y : Pos, f y z := by
    intro z
    have hint := trkA2_DKQ_integrand_integrable hφ ha hGmeas hG2 z
    have hcomm := (innerSL ℝ (Q z)).integral_comp_comm
      (φ := fun y : Pos => trkA2_DKernelCLM φ a (z - y) (G y)) hint
    rw [← innerSL_apply_apply ℝ (Q z) (trkA2_DKQ φ a G z)]
    rw [trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := G) z]
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simpa [innerSL_apply_apply] using (hpt y z).symm
  calc ∫ y : Pos, inner ℝ (trkA2_DKQ φ a Q y) (G y)
      = ∫ y : Pos, ∫ z : Pos, f y z := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => hLHS y)
    _ = ∫ z : Pos, ∫ y : Pos, f y z := hswap
    _ = ∫ z : Pos, inner ℝ (Q z) (trkA2_DKQ φ a G z) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact (hRHS z).symm

end VPFPChaos.Tracking.A2
