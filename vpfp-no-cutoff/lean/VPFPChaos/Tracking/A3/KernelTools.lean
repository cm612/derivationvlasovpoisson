module

public import VPFPChaos.Tracking.A2.Basic
public import VPFPChaos.Tracking.A2.ConvolutionTools
public import VPFPChaos.Tracking.A2.RieszIdent
public import VPFPChaos.Tracking.A2.KernelHormander
public import VPFPChaos.Tracking.A3.KernelBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A3 support: uniform decay and pointwise convergence of the mollified kernel

We record the uniform inverse-square bound for `K_a = K * φ_a` for `0 < a ≤ 1` and
the pointwise convergence `K_{1/(n+1)} z → K z` for `z ≠ 0` that let us remove the
mollifier from the A3 field estimate.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Pointwise Topology

open VPFPChaos.Tracking.A2
open VPFPChaos.Tracking.Interface

/-- Integral representation of the mollified kernel. -/
lemma trkA3_K_repr {φ : Pos → ℝ} (a : ℝ) (x : Pos) :
    trkA2_K φ a x = ∫ y : Pos, trkA2_phiA φ a y • kC (x - y) := by
  unfold trkA2_K CoulombCutoff.kernelConv
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [trkA2_coulombKernel_one]

/-- Uniform inverse-square bound for the mollified kernel when `0 < a ≤ 1`. -/
theorem trkA3_K_norm_inv_sq {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ z : Pos,
      ‖trkA2_K φ a z‖ ≤ C * ‖z‖ ^ (-(2 : ℝ)) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := trkA2_K_bound hφ (a := 1) zero_lt_one
  refine ⟨max C₀ 4, by positivity, ?_⟩
  intro a ha ha1 z
  by_cases hz : z = 0
  · subst hz
    rw [trkA2_K_zero hφ ha, norm_zero]
    have hzr : (0 : ℝ) ^ (-(2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
    rw [hzr, mul_zero]
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hle : a ≤ ‖z‖
  · have hd := trkA2_K_decay hφ ha hle
    refine hd.trans ?_
    have h4 : (4 : ℝ) ≤ max C₀ 4 := le_max_right _ _
    exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hzn.le _)
  · have hlt : ‖z‖ < a := lt_of_not_ge hle
    have hscale := trkA2_K_scale (φ := φ) ha z
    rw [hscale, norm_smul]
    have hinv_nonneg : 0 ≤ (a ^ 2)⁻¹ := by positivity
    have hnorminv : ‖(a ^ 2)⁻¹‖ = (a ^ 2)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hinv_nonneg]
    rw [hnorminv]
    have hK₁ : ‖trkA2_K φ 1 (a⁻¹ • z)‖ ≤ C₀ := hC₀ _
    have hstep : (a ^ 2)⁻¹ * ‖trkA2_K φ 1 (a⁻¹ • z)‖ ≤ (a ^ 2)⁻¹ * C₀ :=
      mul_le_mul_of_nonneg_left hK₁ hinv_nonneg
    have ha_neg : a ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ := by
      rw [Real.rpow_neg ha.le]
      norm_num [Real.rpow_natCast]
    have hpow_le : (a ^ 2)⁻¹ ≤ ‖z‖ ^ (-(2 : ℝ)) := by
      rw [← ha_neg]
      exact Real.rpow_le_rpow_of_nonpos hzn hlt.le (by norm_num : (-(2 : ℝ)) ≤ 0)
    have hC_le : C₀ ≤ max C₀ 4 := le_max_left _ _
    calc (a ^ 2)⁻¹ * ‖trkA2_K φ 1 (a⁻¹ • z)‖
        ≤ (a ^ 2)⁻¹ * C₀ := hstep
      _ ≤ ‖z‖ ^ (-(2 : ℝ)) * max C₀ 4 := by
          exact mul_le_mul hpow_le hC_le hC₀0 (Real.rpow_nonneg hzn.le _)
      _ = max C₀ 4 * ‖z‖ ^ (-(2 : ℝ)) := by ring

/-- Continuity of the Coulomb kernel at every nonzero point. -/
lemma trkA3_kC_continuousAt {z : Pos} (hz : z ≠ 0) : ContinuousAt kC z := by
  unfold kC
  have hnorm : ContinuousAt (fun w : Pos => ‖w‖) z := continuous_norm.continuousAt
  have hpow : ContinuousAt (fun w : Pos => ‖w‖ ^ 3) z := hnorm.pow 3
  have hinv : ContinuousAt (fun w : Pos => (‖w‖ ^ 3)⁻¹) z :=
    hpow.inv₀ (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz))
  exact hinv.smul continuousAt_id

/-- The mollified kernel is the vector-valued convolution `φ_a * K`. -/
lemma trkA3_K_eq_convolution {φ : Pos → ℝ} (a : ℝ) (x : Pos) :
    trkA2_K φ a x =
      MeasureTheory.convolution (trkA2_phiA φ a) kC
        (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure Pos) x := by
  rw [trkA3_K_repr]
  rw [MeasureTheory.convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.lsmul_apply]

/-- Pointwise convergence of the mollified kernel to the Coulomb kernel along `a = 1/(n+1)`. -/
lemma trkA3_K_tendsto_kC {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {z : Pos} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => trkA2_K φ (1 / ((n : ℝ) + 1)) z) atTop (𝓝 (kC z)) := by
  have hcont : ContinuousAt kC z := trkA3_kC_continuousAt hz
  have hsupp : Tendsto
      (fun n : ℕ => Function.support (trkA2_phiA φ (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (0 : Pos)).smallSets := by
    rw [Filter.tendsto_smallSets_iff]
    intro t ht
    rw [Metric.mem_nhds_iff] at ht
    obtain ⟨δ, hδ0, hδsub⟩ := ht
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    set a : ℝ := 1 / ((n : ℝ) + 1) with hadef
    have hna : 0 < (n : ℝ) + 1 := by positivity
    have ha : 0 < a := by positivity
    have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) / δ < (n : ℝ) + 1 := by linarith
    have haδ : a < δ := by
      rw [hadef, div_lt_iff₀ hna]
      have := (div_lt_iff₀ hδ0).mp hn1
      linarith
    intro y hy
    have hle : y ∈ closedBall (0 : Pos) (a / 2) :=
      trkA2_phiA_support_subset hφ ha hy
    have hnorm : ‖y‖ ≤ a / 2 := by simpa [mem_closedBall, dist_zero_right] using hle
    have hball : y ∈ ball (0 : Pos) δ := by
      rw [mem_ball, dist_zero_right]
      linarith
    exact hδsub hball
  have hlim : Tendsto
      (fun n : ℕ =>
        MeasureTheory.convolution (trkA2_phiA φ (1 / ((n : ℝ) + 1))) kC
          (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure Pos) z)
      atTop (𝓝 (kC z)) := by
    refine MeasureTheory.convolution_tendsto_right
      (g := fun _ : ℕ => kC) (l := atTop) (x₀ := z) (z₀ := kC z)
      (φ := fun n : ℕ => trkA2_phiA φ (1 / ((n : ℝ) + 1)))
      (k := fun _ : ℕ => z) ?_ ?_ hsupp ?_ ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℕ)] with n hn x
      exact trkA2_phiA_nonneg hφ (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity) x
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℕ)] with n hn
      have ha : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      exact trkA2_phiA_integral hφ ha
    · exact Filter.Eventually.of_forall fun n => trkA3_pair_measurable_kC.aestronglyMeasurable
    · have h : Tendsto (fun p : ℕ × Pos => kC p.2) (atTop ×ˢ 𝓝 z) (𝓝 (kC z)) :=
        hcont.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 z))
      exact h
    · exact tendsto_const_nhds
  refine hlim.congr (fun n => ?_)
  exact (trkA3_K_eq_convolution (φ := φ) (1 / ((n : ℝ) + 1)) z).symm

end VPFPChaos.Tracking.A3
