module

public import VPFPChaos.Tracking.A2.KernelHormander
public import VPFPChaos.Tracking.A2.L2Extension
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A2: the second Riesz operator on integrable fields

We record the basic facts about `T_a Q = φ_a * DK * Q` for measurable integrable fields `Q`:
integrability and measurability of the convolution integrand, continuity of `T_a Q`,
linearity on `L¹`, and the pointwise `L¹` Cauchy–Schwarz-style domination.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- A uniform-in-`x` bound for the smoothed kernel `DK_a(x)` from the direct estimate. -/
lemma trkA2_DKernelCLM_bound_global {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Pos, ‖trkA2_DKernelCLM φ a w‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := trkA2_DKernel_bound hφ ha
  refine ⟨C, hC0, fun w => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v => ?_
  change ‖(fderiv ℝ (trkA2_K φ a) w) v‖ ≤ C * ‖v‖
  rw [← trkA2_DKernel_eq_fderiv hφ ha w v]
  exact hC w v

/-- Measurability in `z` of `z ↦ k(y - z) (Q z)` for continuous `k` and measurable `Q`. -/
lemma trkA2_measurable_CLM_apply {k : Pos → (Pos →L[ℝ] Pos)} (hk : Continuous k)
    {Q : Pos → Pos} (hQ : Measurable Q) (y : Pos) :
    Measurable (fun z : Pos => k (y - z) (Q z)) := by
  refine trkA2_measurable_pos (fun j => ?_)
  have hEq : (fun z : Pos => (k (y - z) (Q z)).ofLp j) = fun z : Pos =>
      ∑ i : Fin 3, Q z i * (k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j := by
    funext z
    exact trkA2_clm_apply_coord (k (y - z)) (Q z) j
  rw [hEq]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hQi : Measurable (fun z : Pos => Q z i) :=
    ((trkA2_coord i).continuous.measurable).comp hQ
  have hKcont : Continuous (fun z : Pos =>
      (k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j) := by
    have hclm : Continuous (fun z : Pos => k (y - z)) :=
      hk.comp (continuous_const.sub continuous_id)
    have happ : Continuous (fun z : Pos =>
        k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
      hclm.clm_apply continuous_const
    exact ((trkA2_coord j).continuous).comp happ
  exact hQi.mul hKcont.measurable

/-- Integrability of the `L¹` convolution integrand. -/
lemma trkA2_DKQ_integrand_integrable_L1 {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ : Integrable Q (volume : Measure Pos)) (y : Pos) :
    Integrable (fun z : Pos => trkA2_DKernelCLM φ a (y - z) (Q z))
      (volume : Measure Pos) := by
  obtain ⟨C, hC0, hC⟩ := trkA2_DKernelCLM_bound_global hφ ha
  have hk_cont : Continuous (trkA2_DKernelCLM φ a) := trkA2_DKernelCLM_continuous hφ ha
  refine (hQ.norm.const_mul C).mono'
    ((trkA2_measurable_CLM_apply hk_cont hQm y).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  calc ‖trkA2_DKernelCLM φ a (y - z) (Q z)‖
      ≤ ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Q z‖ :=
        (trkA2_DKernelCLM φ a (y - z)).le_opNorm (Q z)
    _ ≤ C * ‖Q z‖ := mul_le_mul_of_nonneg_right (hC (y - z)) (norm_nonneg _)

/-- Continuity of `T_a Q` for measurable integrable `Q`. -/
lemma trkA2_DKQ_continuous_L1 {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ : Integrable Q (volume : Measure Pos)) :
    Continuous (fun y : Pos => trkA2_DKQ φ a Q y) := by
  obtain ⟨C, hC0, hC⟩ := trkA2_DKernelCLM_bound_global hφ ha
  have hk_cont : Continuous (trkA2_DKernelCLM φ a) := trkA2_DKernelCLM_continuous hφ ha
  let F : Pos → Pos → Pos := fun y z => trkA2_DKernelCLM φ a (y - z) (Q z)
  have hcont : Continuous (fun y : Pos => ∫ z : Pos, F y z) := by
    refine continuous_of_dominated (μ := (volume : Measure Pos))
      (bound := fun z : Pos => C * ‖Q z‖) (F := F) ?_ ?_ (hQ.norm.const_mul C) ?_
    · intro y
      exact (trkA2_measurable_CLM_apply hk_cont hQm y).aestronglyMeasurable
    · intro y
      refine Filter.Eventually.of_forall fun z => ?_
      calc ‖F y z‖ = ‖trkA2_DKernelCLM φ a (y - z) (Q z)‖ := rfl
        _ ≤ ‖trkA2_DKernelCLM φ a (y - z)‖ * ‖Q z‖ :=
            (trkA2_DKernelCLM φ a (y - z)).le_opNorm (Q z)
        _ ≤ C * ‖Q z‖ := mul_le_mul_of_nonneg_right (hC (y - z)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hz : Continuous (fun y : Pos => trkA2_DKernelCLM φ a (y - z)) :=
        hk_cont.comp (continuous_id.sub continuous_const)
      exact (hz.clm_apply continuous_const)
  have hEq : (fun y : Pos => ∫ z : Pos, F y z) = fun y => trkA2_DKQ φ a Q y := by
    funext y
    exact (trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q) y).symm
  rwa [hEq] at hcont

/-- `T_a` is additive on integrable fields. -/
lemma trkA2_DKQ_add_L1 {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) {Q1 Q2 : Pos → Pos}
    (hQ1m : Measurable Q1) (hQ2m : Measurable Q2)
    (hQ1 : Integrable Q1 (volume : Measure Pos))
    (hQ2 : Integrable Q2 (volume : Measure Pos)) (y : Pos) :
    trkA2_DKQ φ a (fun z => Q1 z + Q2 z) y =
      trkA2_DKQ φ a Q1 y + trkA2_DKQ φ a Q2 y := by
  let k := trkA2_DKernelCLM φ a
  have h1 := trkA2_DKQ_integrand_integrable_L1 hφ ha hQ1m hQ1 y
  have h2 := trkA2_DKQ_integrand_integrable_L1 hφ ha hQ2m hQ2 y
  have hrepr := fun Q => trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := Q) y
  rw [hrepr (fun z => Q1 z + Q2 z), hrepr Q1, hrepr Q2]
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [k]
  rw [map_add]

/-- `T_a` sends zero to zero. -/
lemma trkA2_DKQ_zero_L1 (φ : Pos → ℝ) {a : ℝ} (ha : 0 < a)
    (hφ : Interface.trkA2_Mollifier φ) (y : Pos) :
    trkA2_DKQ φ a (fun _ : Pos => (0 : Pos)) y = 0 := by
  rw [trkA2_DKQ_eq_integral_CLM φ ha hφ (Q := fun _ : Pos => (0 : Pos)) y]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
  simp

/-- `T_a` is a finite sum on integrable fields. -/
lemma trkA2_DKQ_finset_sum_L1 {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ)
    {a : ℝ} (ha : 0 < a) {ι : Type*} (s : Finset ι) (Q : ι → Pos → Pos)
    (hQm : ∀ i ∈ s, Measurable (Q i))
    (hQ : ∀ i ∈ s, Integrable (Q i) (volume : Measure Pos)) (y : Pos) :
    trkA2_DKQ φ a (fun z => ∑ i ∈ s, Q i z) y =
      ∑ i ∈ s, trkA2_DKQ φ a (Q i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using trkA2_DKQ_zero_L1 φ ha hφ y
  | @insert i s hi ih =>
    have hQim : Measurable (Q i) := hQm i (Finset.mem_insert_self i s)
    have hQis : Measurable (fun z => ∑ j ∈ s, Q j z) := by
      refine Finset.measurable_sum _ fun j hj => ?_
      exact hQm j (Finset.mem_insert_of_mem hj)
    have hQi : Integrable (Q i) (volume : Measure Pos) := hQ i (Finset.mem_insert_self i s)
    have hQsi : Integrable (fun z => ∑ j ∈ s, Q j z) (volume : Measure Pos) := by
      refine integrable_finsetSum _ fun j hj => ?_
      exact hQ j (Finset.mem_insert_of_mem hj)
    have hfun : (fun z : Pos => ∑ j ∈ insert i s, Q j z) =
        fun z => Q i z + ∑ j ∈ s, Q j z := by
      funext z
      rw [Finset.sum_insert hi]
    rw [hfun, trkA2_DKQ_add_L1 hφ ha hQim hQis hQi hQsi y]
    rw [Finset.sum_insert hi]
    congr 1
    exact ih (fun j hj => hQm j (Finset.mem_insert_of_mem hj))
      (fun j hj => hQ j (Finset.mem_insert_of_mem hj))

end VPFPChaos.Tracking.A2
