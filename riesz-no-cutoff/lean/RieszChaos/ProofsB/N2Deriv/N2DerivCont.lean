module

public import RieszChaos.ProofsB.N2Deriv.N2DerivMain
public import RieszChaos.ProofsB.N2.N2TimePair
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# N2: continuity and phase differentiability of the annular kernels
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma continuous_cut_norm {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {s : ℝ} (hs : 0 < s) :
    Continuous (fun Y : Pos => χ (‖Y‖ / s)) :=
  continuous_iff_continuousAt.mpr fun Y =>
    (smoothCutoff_differentiableAt_cut_norm hχ hs Y).continuousAt

lemma continuous_rawKernelFun {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) :
    Continuous (rawKernelFun α χ B c ν) := by
  have hcB' : Continuous (fun p : Pos × Pos => χ (‖p.1‖ / B) - χ (‖p.1‖ / c)) :=
    ((continuous_cut_norm hχ hB).comp continuous_fst).sub
      ((continuous_cut_norm hχ hc).comp continuous_fst)
  have hcν : Continuous (fun p : Pos × Pos => 1 - χ (‖p.2‖ / ν)) :=
    continuous_const.sub ((continuous_cut_norm hχ hν).comp continuous_snd)
  have hcut : Continuous (fun p : Pos × Pos => cutFactor χ B c ν p.1 p.2) := by
    unfold cutFactor
    exact hcB'.mul hcν
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hY : p.1 = 0
  · have hev : rawKernelFun α χ B c ν =ᶠ[𝓝 p] fun _ => (0 : Pos) := by
      have hball : Metric.ball p c ∈ 𝓝 p := Metric.ball_mem_nhds p hc
      filter_upwards [hball] with q hq
      have hd : ‖q - p‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hq
      have h1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by simpa using norm_fst_le (q - p)
      have h2 : ‖q.1‖ < c := by
        rw [hY, sub_zero] at h1
        linarith
      exact rawKernelFun_eq_zero_of_norm_lt hχ hB hc hcB h2
    exact Filter.EventuallyEq.continuousAt hev
  · have hcutc : ContinuousAt (fun q : Pos × Pos => cutFactor χ B c ν q.1 q.2) p :=
      hcut.continuousAt
    have hKc : ContinuousAt (fun q : Pos × Pos => rieszKernel α q.1) p :=
      (hasFDerivAt_rieszKernel hY).continuousAt.comp continuous_fst.continuousAt
    have hsm := hcutc.smul hKc
    refine hsm.congr ?_
    filter_upwards with q
    rfl

lemma continuous_rawKernel_clamped {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) :
    Continuous (fun q : ℝ × Phase × Phase =>
      rawKernel α χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) := by
  have hflow := continuous_flow_clamped (f := f) hframe hs hL0 hL1
  have hmap1 : Continuous (fun q : ℝ × Phase × Phase => (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hmap2 : Continuous (fun q : ℝ × Phase × Phase => (q.1, q.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hf1 : Continuous (fun q : ℝ × Phase × Phase =>
      Φ (s + clamp01 L q.1) s q.2.1) := hflow.comp hmap1
  have hf2 : Continuous (fun q : ℝ × Phase × Phase =>
      Φ (s + clamp01 L q.1) s q.2.2) := hflow.comp hmap2
  have hrel : Continuous (fun q : ℝ × Phase × Phase =>
      (relPos Φ (s + clamp01 L q.1) s q.2.1 q.2.2,
        relVel Φ (s + clamp01 L q.1) s q.2.1 q.2.2)) := by
    unfold relPos relVel
    exact ((continuous_fst.comp hf1).sub (continuous_fst.comp hf2)).prodMk
      ((continuous_snd.comp hf1).sub (continuous_snd.comp hf2))
  have hcomp : Continuous (fun q : ℝ × Phase × Phase =>
      rawKernelFun α χ B c ν (relPos Φ (s + clamp01 L q.1) s q.2.1 q.2.2,
        relVel Φ (s + clamp01 L q.1) s q.2.1 q.2.2)) :=
    (continuous_rawKernelFun hχ hB hc hν hcB).comp hrel
  exact hcomp.congr fun q =>
    (rawKernel_eq_fun α χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2).symm

set_option maxHeartbeats 600000 in
lemma continuous_centredKernel_clamped {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hα : 0 < α)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) :
    Continuous (fun q : ℝ × Phase × Phase =>
      centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let μ := vlasovMeasure f s
  have hraw := continuous_rawKernel_clamped (f := f) hframe hs hL0 hL1 hχ hB hc hν hcB
  -- centring, as an integral over the second phase variable
  let R : (ℝ × Phase) → Phase → Pos := fun p w =>
    rawKernel α χ B c ν Φ (s + clamp01 L p.1) s p.2 w
  have hRcont : Continuous (fun q : (ℝ × Phase) × Phase => R q.1 q.2) := by
    have hmap : Continuous (fun q : (ℝ × Phase) × Phase =>
        ((q.1.1, (q.1.2, q.2)) : ℝ × Phase × Phase)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    simpa [Function.comp_def, R] using hraw.comp hmap
  have hRmeas : ∀ p : ℝ × Phase, AEStronglyMeasurable (R p) μ := by
    intro p
    have hr : s + clamp01 L p.1 ∈ profileTimeInterval T := by
      have hcl := clamp01_mem hL0 p.1
      exact ⟨by linarith [hs.1, hcl.1], by linarith [hs.2, hcl.2, hL1]⟩
    exact aeStronglyMeasurable_rawKernel_row (f := f) hframe hr hsprof hχ hB hc hν p.2
  have hRbound : ∀ p : ℝ × Phase, ∀ᵐ w ∂μ, ‖R p w‖ ≤ c ^ (-α) := by
    intro p
    filter_upwards with w
    exact norm_rawKernel_le_cpow hα hχ hB hc hν hcB Φ _ _ p.2 w
  have hRint : Integrable (fun _ : Phase => c ^ (-α)) μ := integrable_const _
  have hRcontw : ∀ w : Phase, Continuous (fun p : ℝ × Phase => R p w) := by
    intro w
    have hmap : Continuous (fun p : ℝ × Phase => ((p.1, (p.2, w)) : ℝ × Phase × Phase)) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    exact (by simpa [Function.comp_def, R] using hraw.comp hmap)
  have hcontcen : Continuous (fun p : ℝ × Phase => ∫ w, R p w ∂μ) :=
    MeasureTheory.continuous_of_dominated (α := Phase) (G := Pos) (X := ℝ × Phase)
      (μ := μ) (F := R) (bound := fun _ : Phase => c ^ (-α))
      hRmeas hRbound hRint (Eventually.of_forall hRcontw)
  have hcent : Continuous (fun q : ℝ × Phase × Phase =>
      centring α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1) := by
    have hproj : Continuous (fun q : ℝ × Phase × Phase => (q.1, q.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hcomp := hcontcen.comp hproj
    convert hcomp using 1
    funext q
    rfl
  have hsub : Continuous (fun q : ℝ × Phase × Phase =>
      rawKernel α χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2 -
        centring α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1) :=
    hraw.sub hcent
  unfold centredKernel
  exact hsub

/-! ## Phase differentiability and crude bounds for `rawKernel` -/

lemma shifted_flow_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ s ∈ Set.Icc 0 T,
      ∀ z z' : Phase, ‖Φ r s z - Φ r s z'‖ ≤ M * ‖z - z'‖ := by
  obtain ⟨M, hM0, hM⟩ := shifted_flow_fderiv_bound hbase hframe
  refine ⟨M, hM0, fun r hr s hs z z' => ?_⟩
  have hdiff : ∀ y : Phase, DifferentiableAt ℝ (fun y : Phase => Φ r s y) y :=
    fun y => (shifted_flow_contDiff hframe hr hs).differentiable (by norm_num) y
  have hbnd : ∀ y ∈ (univ : Set Phase), ‖fderiv ℝ (fun y : Phase => Φ r s y) y‖ ≤ M :=
    fun y _ => hM r hr s hs y
  have h := (convex_univ (𝕜 := ℝ) : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
    (s := univ) (f := fun y : Phase => Φ r s y) (fun y _ => hdiff y) (fun y hy => hbnd y hy) (mem_univ z') (mem_univ z)
  simpa [Real.norm_eq_abs, norm_sub_rev] using h

lemma continuous_rawKernel_pair {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) :
    Continuous (fun p : Phase × Phase => rawKernel α χ B c ν Φ r s p.1 p.2) := by
  have hflow := continuous_flow_shifted hframe hr hs
  have hf1 : Continuous (fun p : Phase × Phase => Φ r s p.1) := hflow.comp continuous_fst
  have hf2 : Continuous (fun p : Phase × Phase => Φ r s p.2) := hflow.comp continuous_snd
  have hrel : Continuous (fun p : Phase × Phase =>
      (relPos Φ r s p.1 p.2, relVel Φ r s p.1 p.2)) := by
    unfold relPos relVel
    exact ((continuous_fst.comp hf1).sub (continuous_fst.comp hf2)).prodMk
      ((continuous_snd.comp hf1).sub (continuous_snd.comp hf2))
  have hcomp : Continuous (fun p : Phase × Phase =>
      rawKernelFun α χ B c ν (relPos Φ r s p.1 p.2, relVel Φ r s p.1 p.2)) :=
    (continuous_rawKernelFun hχ hB hc hν hcB).comp hrel
  exact hcomp.congr fun p => (rawKernel_eq_fun α χ B c ν Φ r s p.1 p.2).symm

lemma differentiableAt_rawKernel_phase {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ Set.Icc 0 T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) (z w : Phase) :
    DifferentiableAt ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z := by
  have hcd : ContDiff ℝ 1 (fun y : Phase => Φ r s y) := shifted_flow_contDiff hframe hr hs
  have hΦd : Differentiable ℝ (fun y : Phase => Φ r s y) := hcd.differentiable (by norm_num)
  have hmap : DifferentiableAt ℝ (fun z' : Phase =>
      (relPos Φ r s z' w, relVel Φ r s z' w)) z := by
    unfold relPos relVel
    have h1 : DifferentiableAt ℝ (fun z' : Phase => Φ r s z') z := hΦd z
    have h2 : DifferentiableAt ℝ (fun z' : Phase => position (Φ r s z')) z :=
      differentiableAt_fst.comp z h1
    have h3 : DifferentiableAt ℝ (fun z' : Phase => velocity (Φ r s z')) z :=
      differentiableAt_snd.comp z h1
    exact (h2.sub (differentiableAt_const _)).prodMk (h3.sub (differentiableAt_const _))
  have hG := rawKernelFun_differentiableAt (α := α) hχ hB hc hν hcB
    (relPos Φ r s z w) (relVel Φ r s z w)
  have hcomp := hG.comp z hmap
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun z' => ?_)
  exact (rawKernel_eq_fun α χ B c ν Φ r s z' w).symm

lemma norm_fderiv_rawKernel_phase_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ profileTimeInterval T, ∀ s ∈ Set.Icc 0 T, ∀ z w : Phase,
      ‖fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z‖ ≤
        (4 * (2 + α) + 6 * Cχ) * M * ((c / 2) ^ (-(3 - d))) +
          Cχ * M * ν⁻¹ * ((c / 2) ^ (-(2 - d))) := by
  obtain ⟨M, hM0, hMlip⟩ := shifted_flow_lipschitz hbase hframe
  refine ⟨M, hM0, ?_⟩
  intro r hr s hs z w
  set Y : Pos := relPos Φ r s z w with hY
  set W : Pos := relVel Φ r s z w with hW
  let φ : Phase → Pos × Pos := fun z' => (relPos Φ r s z' w, relVel Φ r s z' w)
  have hφ : ∀ z' : Phase, ‖(φ z').1 - Y‖ ≤ M * ‖z' - z‖ ∧ ‖(φ z').2 - W‖ ≤ M * ‖z' - z‖ := by
    intro z'
    have hz := hMlip r hr s hs z' z
    constructor
    · have hEq : relPos Φ r s z' w - Y =
          position (Φ r s z') - position (Φ r s z) := by
        rw [hY]; unfold relPos; abel
      rw [hEq]
      exact (norm_fst_le _).trans hz
    · have hEq : relVel Φ r s z' w - W =
          velocity (Φ r s z') - velocity (Φ r s z) := by
        rw [hW]; unfold relVel; abel
      rw [hEq]
      exact (norm_snd_le _).trans hz
  have hdy : (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) =
      fun z' : Phase => rawKernelFun α χ B c ν (φ z') := by
    funext z'
    exact rawKernel_eq_fun α χ B c ν Φ r s z' w
  have hmain := fderiv_slice_rawKernel_le (H := Phase) (α := α) (B := B) (c := c)
    (ν := ν) (d := d) (A := M) (Bv := M) hχ hB hc hν hcB hα hd0 hdα h2B hCχ0 hCχ
    hM0 hM0 Y W (v₀ := z) (φ := φ) hφ
  have hle : (if ‖Y‖ < c / 2 ∨ 2 * B < ‖Y‖ then 0 else
        (4 * (2 + α) + 6 * Cχ) * M * ‖Y‖ ^ (-(3 - d)) +
          Cχ * M * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0)) ≤
      (4 * (2 + α) + 6 * Cχ) * M * ((c / 2) ^ (-(3 - d))) +
        Cχ * M * ν⁻¹ * ((c / 2) ^ (-(2 - d))) := by
    by_cases hout : ‖Y‖ < c / 2 ∨ 2 * B < ‖Y‖
    · rw [if_pos hout]; positivity
    · rw [if_neg hout]
      push_neg at hout
      obtain ⟨hYc, hY2B⟩ := hout
      have hYpos : 0 < ‖Y‖ := by linarith
      have hYhalf : c / 2 ≤ ‖Y‖ := hYc
      have hpow3 : ‖Y‖ ^ (-(3 - d)) ≤ (c / 2) ^ (-(3 - d)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hYhalf (by linarith [hd0, hdα])
      have hpow2 : ‖Y‖ ^ (-(2 - d)) ≤ (c / 2) ^ (-(2 - d)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hYhalf (by linarith [hd0])
      have hK1 : 0 ≤ 4 * (2 + α) + 6 * Cχ := by positivity
      have hK1' : 0 ≤ (4 * (2 + α) + 6 * Cχ) * M * ‖Y‖ ^ (-(3 - d)) := by positivity
      have hT1 : (4 * (2 + α) + 6 * Cχ) * M * ‖Y‖ ^ (-(3 - d)) ≤
          (4 * (2 + α) + 6 * Cχ) * M * (c / 2) ^ (-(3 - d)) := by gcongr
      have hT2 : Cχ * M * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) * (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0) ≤
          Cχ * M * ν⁻¹ * (c / 2) ^ (-(2 - d)) := by
        have hind : (if ‖W‖ ≤ 3 * ν then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have h1 : Cχ * M * ν⁻¹ * ‖Y‖ ^ (-(2 - d)) ≤ Cχ * M * ν⁻¹ * (c / 2) ^ (-(2 - d)) := by
          gcongr
        exact (mul_le_mul_of_nonneg_left hind (by positivity)).trans (by simpa using h1)
      exact add_le_add hT1 hT2
  rw [hdy]
  exact hmain.trans hle

set_option maxHeartbeats 600000 in
lemma measurable_fderiv_rawKernel_phase_param {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) :
    Measurable (fun p : Phase × Phase =>
      fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' p.1) p.2) := by
  have hflow := continuous_flow_shifted hframe hr hs
  have hfz : Continuous (fun q : Phase × Phase => Φ r s q.2) := hflow.comp continuous_snd
  have hfw : Continuous (fun q : Phase × Phase => Φ r s q.1) := hflow.comp continuous_fst
  have hrel : Continuous (fun q : Phase × Phase =>
      (relPos Φ r s q.2 q.1, relVel Φ r s q.2 q.1)) := by
    unfold relPos relVel
    exact ((continuous_fst.comp hfz).sub (continuous_fst.comp hfw)).prodMk
      ((continuous_snd.comp hfz).sub (continuous_snd.comp hfw))
  have hcomp : Continuous (fun q : Phase × Phase =>
      rawKernelFun α χ B c ν (relPos Φ r s q.2 q.1, relVel Φ r s q.2 q.1)) :=
    (continuous_rawKernelFun hχ hB hc hν hcB).comp hrel
  have hcont : Continuous (Function.uncurry (fun (w : Phase) (z : Phase) =>
      rawKernel α χ B c ν Φ r s z w)) := by
    change Continuous (fun q : Phase × Phase => rawKernel α χ B c ν Φ r s q.2 q.1)
    exact hcomp.congr fun q => (rawKernel_eq_fun α χ B c ν Φ r s q.2 q.1).symm
  exact measurable_fderiv_with_param (𝕜 := ℝ) hcont

lemma aeStronglyMeasurable_fderiv_rawKernel_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) (z : Phase) :
    AEStronglyMeasurable (fun w : Phase =>
      fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z)
      (vlasovMeasure f s) := by
  have hm := measurable_fderiv_rawKernel_phase_param (f := f) hframe hr hs hχ hB hc hν hcB
  have hcomp : Measurable (fun w : Phase =>
      (fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z)) := by
    have hmap : Measurable (fun w : Phase => ((w, z) : Phase × Phase)) :=
      measurable_id.prodMk measurable_const
    have := hm.comp hmap
    simpa [Function.comp_def] using this
  exact hcomp.aestronglyMeasurable

lemma hasFDerivAt_centring_phase {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ Set.Icc 0 T) (z : Phase) :
    HasFDerivAt (fun z' : Phase => centring α f χ B c ν Φ r s z')
      (∫ w : Phase, fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z
        ∂(vlasovMeasure f s)) z := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  obtain ⟨Cχ, hCχ0, hCχ⟩ := smoothCutoff_exists_deriv_bound hχ
  obtain ⟨M, hM0, hM⟩ := norm_fderiv_rawKernel_phase_le (f := f) hbase hframe
    hχ hB hc hν hcB hα hd0 hdα h2B hCχ0 hCχ
  have hMr := hM r hr s hs
  let Ccrude : ℝ := (4 * (2 + α) + 6 * Cχ) * M * ((c / 2) ^ (-(3 - d))) +
    Cχ * M * ν⁻¹ * ((c / 2) ^ (-(2 - d)))
  have hCcrude0 : 0 ≤ Ccrude := by positivity
  let F : Phase → Phase → Pos := fun z w => rawKernel α χ B c ν Φ r s z w
  let F' : Phase → Phase → Phase →L[ℝ] Pos := fun z w =>
    fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z
  have hFmeas : ∀ᶠ z' in 𝓝 z, AEStronglyMeasurable (F z') (vlasovMeasure f s) := by
    refine Eventually.of_forall fun z' => ?_
    exact aeStronglyMeasurable_rawKernel_row (f := f) hframe hr hsprof hχ hB hc hν z'
  have hFint : Integrable (F z) (vlasovMeasure f s) := by
    exact integrable_rawKernel_row (f := f) hframe hr hsprof hχ hB hc hν hcB hα z
  have hF'meas : AEStronglyMeasurable (F' z) (vlasovMeasure f s) := by
    exact aeStronglyMeasurable_fderiv_rawKernel_row (f := f) hframe hr hsprof hχ hB hc hν hcB z
  have hbound : ∀ᵐ w : Phase ∂(vlasovMeasure f s), ∀ z' ∈ (univ : Set Phase),
      ‖F' z' w‖ ≤ Ccrude := by
    filter_upwards with w z' _
    simpa [F', Ccrude] using hMr z' w
  have hint : Integrable (fun _ : Phase => Ccrude) (vlasovMeasure f s) := integrable_const _
  have hdiff : ∀ᵐ w : Phase ∂(vlasovMeasure f s), ∀ z' ∈ (univ : Set Phase),
      HasFDerivAt (F · w) (F' z' w) z' := by
    filter_upwards with w z' _
    exact (differentiableAt_rawKernel_phase hframe hr hs hχ hB hc hν hcB z' w).hasFDerivAt
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (x₀ := z) (s := (univ : Set Phase))
    (bound := fun _ : Phase => Ccrude) (μ := vlasovMeasure f s)
    univ_mem hFmeas hFint hF'meas hbound hint hdiff
  have hfun : (fun z' : Phase => centring α f χ B c ν Φ r s z') =
      fun z' => ∫ w : Phase, F z' w ∂(vlasovMeasure f s) := rfl
  rw [hfun]
  exact hmain

lemma hasFDerivAt_centredKernel_phase {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ Set.Icc 0 T) (z w : Phase) :
    HasFDerivAt (fun z' : Phase => centredKernel α f χ B c ν Φ r s z' w)
      (fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z -
        ∫ w' : Phase, fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w') z
          ∂(vlasovMeasure f s)) z := by
  have hraw := (differentiableAt_rawKernel_phase hframe hr hs hχ hB hc hν hcB z w).hasFDerivAt
  have hcen := hasFDerivAt_centring_phase (f := f) hbase hframe hχ hB hc hν hcB hα hd0 hdα h2B
    hr hs z
  have hsub := hraw.sub hcen
  change HasFDerivAt (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w -
      centring α f χ B c ν Φ r s z') _ z at hsub
  exact hsub

end RieszChaos.N2
