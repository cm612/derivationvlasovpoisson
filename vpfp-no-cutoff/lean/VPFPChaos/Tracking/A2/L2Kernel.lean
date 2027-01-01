module

public import VPFPChaos.Tracking.A2.L2Bound
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# A2: the `L²` kernel bound and pointwise Cauchy–Schwarz estimate

The smoothed kernel `DK_a` is square-integrable in its argument, with a norm uniform in
the translation parameter. This yields a pointwise `L²` Cauchy–Schwarz bound for
`DK_a * Q` valid for every measurable `L²` field `Q`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- The smoothed second Riesz kernel as a continuous linear map. -/
noncomputable def trkA2_DKernelCLM (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos →L[ℝ] Pos :=
  fderiv ℝ (trkA2_K φ a) x

/-- `trkA2_DKernelCLM` is continuous. -/
lemma trkA2_DKernelCLM_continuous {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) : Continuous (trkA2_DKernelCLM φ a) := by
  unfold trkA2_DKernelCLM
  exact (trkA2_K_contDiff hφ ha).continuous_fderiv (by simp)

/-- Decay of the kernel derivative as a continuous linear map. -/
lemma trkA2_DKernelCLM_decay {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, 2 * a ≤ ‖x‖ →
      ‖trkA2_DKernelCLM φ a x‖ ≤ C * ‖x‖ ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC, hdec⟩ := trkA2_DKernel_decay hφ ha
  refine ⟨C, hC, fun x hx => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun v => ?_
  · exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  change ‖(fderiv ℝ (trkA2_K φ a) x) v‖ ≤ C * ‖x‖ ^ (-(2 : ℝ)) * ‖v‖
  rw [← trkA2_DKernel_eq_fderiv hφ ha x v]
  exact hdec x v hx

/-- The squared norm of the kernel derivative is integrable. -/
lemma trkA2_DKernelCLM_integrable_sq {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) :
    Integrable (fun x : Pos => ‖trkA2_DKernelCLM φ a x‖ ^ 2) (volume : Measure Pos) := by
  obtain ⟨C, hC, hdec⟩ := trkA2_DKernelCLM_decay hφ ha
  exact trkA2_integrable_sq_of_decay (trkA2_DKernelCLM_continuous hφ ha) hC
    (by positivity : (0 : ℝ) < 2 * a) hdec

/-- The shifted kernel derivative has the same squared `L²` integral. -/
lemma trkA2_DKernelCLM_shift_integral {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (y : Pos) :
    (∫ z : Pos, ‖trkA2_DKernelCLM φ a (y - z)‖ ^ 2) =
      ∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ 2 :=
  integral_sub_left_eq_self (μ := (volume : Measure Pos))
    (fun x : Pos => ‖trkA2_DKernelCLM φ a x‖ ^ 2) y

/-- Scalar Cauchy–Schwarz for a product of nonnegative functions with square-integrable
factors. -/
lemma trkA2_integral_mul_le_sqrt {f g : Pos → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ x : Pos, 0 ≤ f x)
    (hf2 : Integrable (fun x : Pos => f x ^ 2) (volume : Measure Pos))
    (hg_meas : AEStronglyMeasurable g (volume : Measure Pos))
    (hg_nn : ∀ x : Pos, 0 ≤ g x)
    (hg2 : Integrable (fun x : Pos => g x ^ 2) (volume : Measure Pos)) :
    (∫ x : Pos, f x * g x) ≤
      Real.sqrt (∫ x : Pos, f x ^ 2) * Real.sqrt (∫ x : Pos, g x ^ 2) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
  have hmem_f : MemLp f (ENNReal.ofReal 2) (volume : Measure Pos) := by
    rw [htwo]
    exact (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).mpr hf2
  have hmem_g : MemLp g (ENNReal.ofReal 2) (volume : Measure Pos) := by
    rw [htwo]
    exact (memLp_two_iff_integrable_sq hg_meas).mpr hg2
  have hpq : (2 : ℝ).HolderConjugate (2 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure Pos))
    (f := f) (g := g) (p := 2) (q := 2) hpq hmem_f hmem_g
  have hfg_eq : (∫ x : Pos, f x * g x) = ∫ x : Pos, ‖f x‖ * ‖g x‖ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hf_nn x), Real.norm_of_nonneg (hg_nn x)]
  have h2f : ∀ x : Pos, ‖f x‖ ^ (2 : ℝ) = f x ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (hf_nn x), Real.rpow_two]
  have h2g : ∀ x : Pos, ‖g x‖ ^ (2 : ℝ) = g x ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (hg_nn x), Real.rpow_two]
  simp_rw [h2f, h2g] at hholder
  have hholder' : (∫ x : Pos, ‖f x‖ * ‖g x‖) ≤
      Real.sqrt (∫ x : Pos, f x ^ 2) * Real.sqrt (∫ x : Pos, g x ^ 2) := by
    simpa [Real.sqrt_eq_rpow] using hholder
  rw [hfg_eq]
  exact hholder'

/-- Pointwise bound for `DK_a * Q` from the `L²` norm of the kernel and of `Q`. -/
theorem trkA2_DKQ_pointwise_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos)) (y : Pos) :
    ‖trkA2_DKQ φ a Q y‖ ≤
      Real.sqrt (∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ 2) *
        Real.sqrt (∫ z : Pos, ‖Q z‖ ^ 2) := by
  let k : Pos → (Pos →L[ℝ] Pos) := trkA2_DKernelCLM φ a
  have hk_cont : Continuous k := trkA2_DKernelCLM_continuous hφ ha
  have hf_cont : Continuous (fun z : Pos => ‖k (y - z)‖) :=
    (hk_cont.comp (continuous_const.sub continuous_id)).norm
  have hf_nn : ∀ z : Pos, 0 ≤ ‖k (y - z)‖ := fun z => norm_nonneg _
  have hk2 : Integrable (fun x : Pos => ‖k x‖ ^ 2) := by
    simpa [k] using trkA2_DKernelCLM_integrable_sq hφ ha
  have hf2 : Integrable (fun z : Pos => ‖k (y - z)‖ ^ 2) :=
    hk2.comp_sub_left y
  have hg_meas : AEStronglyMeasurable (fun z : Pos => ‖Q z‖) (volume : Measure Pos) :=
    hQm.norm.aestronglyMeasurable
  have hg_nn : ∀ z : Pos, 0 ≤ ‖Q z‖ := fun z => norm_nonneg _
  have hprod_int : Integrable (fun z : Pos => ‖k (y - z)‖ * ‖Q z‖) :=
    trkA2_integrable_mul_of_sq hf_cont.aestronglyMeasurable hg_meas hf2 hQ2
  -- Measurability and integrability of the vector integrand.
  let zin : Pos → Pos := fun z : Pos => k (y - z) (Q z)
  have hzin_meas : Measurable zin := by
    refine trkA2_measurable_pos (fun j => ?_)
    have hEq : (fun z : Pos => (zin z).ofLp j) = fun z : Pos =>
        ∑ i : Fin 3, Q z i * (k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j := by
      funext z
      exact trkA2_clm_apply_coord (k (y - z)) (Q z) j
    rw [hEq]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hQi : Measurable (fun z : Pos => Q z i) :=
      ((trkA2_coord i).continuous.measurable).comp hQm
    have hKcont : Continuous (fun z : Pos =>
        (k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) j) := by
      have hclm : Continuous (fun z : Pos => k (y - z)) :=
        hk_cont.comp (continuous_const.sub continuous_id)
      have happ : Continuous (fun z : Pos =>
          k (y - z) (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
        hclm.clm_apply continuous_const
      exact ((trkA2_coord j).continuous).comp happ
    exact hQi.mul hKcont.measurable
  have hzin_int : Integrable zin (volume : Measure Pos) := by
    refine hprod_int.mono' hzin_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have hle : ‖zin z‖ ≤ ‖k (y - z)‖ * ‖Q z‖ :=
      (k (y - z)).le_opNorm (Q z)
    simpa [Real.norm_eq_abs] using hle
  have hbound : ‖∫ z : Pos, k (y - z) (Q z)‖ ≤
      ∫ z : Pos, ‖k (y - z)‖ * ‖Q z‖ := by
    refine (norm_integral_le_integral_norm zin).trans ?_
    refine integral_mono hzin_int.norm hprod_int fun z => ?_
    exact (k (y - z)).le_opNorm (Q z)
  have hcs := trkA2_integral_mul_le_sqrt hf_cont hf_nn hf2 hg_meas hg_nn hQ2
  have hrepr : trkA2_DKQ φ a Q y = ∫ z : Pos, k (y - z) (Q z) := by
    unfold trkA2_DKQ
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change trkA2_DKernel φ a (y - z) (Q z) = fderiv ℝ (trkA2_K φ a) (y - z) (Q z)
    exact trkA2_DKernel_eq_fderiv hφ ha (y - z) (Q z)
  rw [hrepr]
  refine hbound.trans ?_
  refine hcs.trans ?_
  have hshiftk : (∫ z : Pos, ‖k (y - z)‖ ^ 2) =
      ∫ x : Pos, ‖trkA2_DKernelCLM φ a x‖ ^ 2 := by
    simpa [k] using trkA2_DKernelCLM_shift_integral hφ ha y
  rw [hshiftk]

end VPFPChaos.Tracking.A2
