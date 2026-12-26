module

public import RieszChaos.ProofsB.M2FourthPair.IncrementFrame
public import RieszChaos.ProofsB.E3Grad.PkernelBridge
public import RieszChaos.ProofsB.E3.RowSup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal BigOperators
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc RieszChaos.ProofsB.SoftGrad

namespace RieszChaos.ProofsB.M2PairFourth

/-- Hilbert–Schmidt bound for the increment of the fixed-frame truncated
quadratic kernel in terms of the row bound `Mrow` of `qKernelD` and the row /
column `L¹` bound `Cq` of the truncated difference kernel. -/
theorem kernelHSSq_projectionFrame_diff_le
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0)
    {Mrow Cq : ℝ} (hMrow0 : 0 ≤ Mrow) (hCq0 : 0 ≤ Cq)
    (hrow : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow)
    (hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |truncatedDifferenceKernel D N s w z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cq)
    (hQrow : ∀ z : Phase,
      (∫⁻ z' : Phase, ENNReal.ofReal |truncatedDifferenceKernel D N s z z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cq) :
    kernelHSSq (vlasovMeasure f 0)
        (fun z z' => exactCoulombProjectionKernel D N s t' z z' -
          exactCoulombProjectionKernel D N s t z z') ≤ (2 * Mrow * Cq) ^ 2 := by
  have hT0 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hσ0 : 0 < σ := D.base.hσ0
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  let CPd : ℝ := 2 * CP / softCutoffScale σ N
  have hCPd0 : 0 ≤ CPd := by dsimp [CPd]; positivity
  have hPmQ : Measurable (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) := by
    have h1 : Measurable (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
    have h2 : Measurable (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
    unfold qKernelD
    exact h1.sub h2
  have hQbP : ∀ z z', |qKernelD D N s t t' z z'| ≤ CPd := by
    intro z z'
    have h1 := hCP N hN1 s hs t' ht' z z'
    have h2 := hCP N hN1 s hs t ht z z'
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h1 h2
    dsimp only [qKernelD]
    have hCPd_eq : CPd = CP * (softCutoffScale σ N)⁻¹ +
        CP * (softCutoffScale σ N)⁻¹ := by
      dsimp [CPd]; rw [div_eq_mul_inv]; ring
    linarith [hsub, h1, h2, hCPd_eq]
  have hQmU : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [truncatedDifferenceKernel_eq_projectionDifferenceKernel]
    exact m14_projectionDifferenceKernel_measurable hf hΦ hT0 hχ hσ0 (by omega : 1 < N) hs
  have hrow_ae : ∀ᵐ z : Phase ∂(vlasovMeasure f 0),
      (∫⁻ w : Phase, ‖truncatedDifferenceKernel D N s z w‖ₑ ∂(vlasovMeasure f 0)) ≤
        ENNReal.ofReal Cq := by
    filter_upwards with z
    have hEq : (fun w : Phase => ‖truncatedDifferenceKernel D N s z w‖ₑ) =
        fun w : Phase => ENNReal.ofReal |truncatedDifferenceKernel D N s z w| := by
      funext w; rw [Real.eNorm_eq_ofReal_abs]
    rw [hEq]
    exact hQrow z
  have hcol_ae : ∀ᵐ z' : Phase ∂(vlasovMeasure f 0),
      (∫⁻ w : Phase, ‖truncatedDifferenceKernel D N s w z'‖ₑ ∂(vlasovMeasure f 0)) ≤
        ENNReal.ofReal Cq := by
    filter_upwards with z'
    have hEq : (fun w : Phase => ‖truncatedDifferenceKernel D N s w z'‖ₑ) =
        fun w : Phase => ENNReal.ofReal |truncatedDifferenceKernel D N s w z'| := by
      funext w; rw [Real.eNorm_eq_ofReal_abs]
    rw [hEq]
    exact hQcol z'
  obtain ⟨TQ, hTQrep, hTQnorm⟩ :=
    exists_represents_of_lintegral_bounds (μ := vlasovMeasure f 0) hQmU hCq0 hCq0 hrow_ae hcol_ae
  have hTQnorm' : ‖TQ‖ ≤ Cq := by
    refine hTQnorm.trans_eq ?_
    rw [show Cq * Cq = Cq ^ 2 by ring, Real.sqrt_sq hCq0]
  obtain ⟨hHS, hHSnorm⟩ :=
    qKernelD_operator_hs_norm D hN1 hs ht ht' hMrow0 hrow
  have hTPrep : RepresentsIntegralOperator (qKernelD D N s t t')
      (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) :=
    qKernelD_represents_e4 D hN1 hs ht ht'
  have hproj := kernelHSSq_projection_le_of_schur
    (μ := vlasovMeasure f 0) (P := qKernelD D N s t t')
    (Q := truncatedDifferenceKernel D N s)
    hPmQ hQmU hCPd0 hCq0 hCq0 hQbP hQcol hQrow hTPrep hTQrep hHS
  have hnormprod : hsNorm (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS * ‖TQ‖ ≤
      Mrow * Cq :=
    mul_le_mul hHSnorm hTQnorm' (norm_nonneg TQ) hMrow0
  have hbound : kernelHSSq (vlasovMeasure f 0)
      (fun z z' => kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
          (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (qKernelD D N s t t') z z') ≤ (2 * Mrow * Cq) ^ 2 := by
    calc kernelHSSq (vlasovMeasure f 0) _
        ≤ (2 * hsNorm (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS * ‖TQ‖) ^ 2 :=
          hproj
      _ ≤ (2 * Mrow * Cq) ^ 2 := by
          have hbase0 : 0 ≤ 2 * hsNorm
              (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS * ‖TQ‖ :=
            mul_nonneg (mul_nonneg (by norm_num) (hsNorm_nonneg _ _)) (norm_nonneg _)
          have hle : 2 * hsNorm
              (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS * ‖TQ‖ ≤
              2 * Mrow * Cq := by nlinarith [hnormprod]
          exact pow_le_pow_left₀ hbase0 hle 2
  rw [← exactCoulombProjectionKernel_diff_eq_frame D hN hs ht ht'] at hbound
  exact hbound


set_option maxHeartbeats 790000 in
/-- Row `L²` bound for the increment of the fixed-frame truncated quadratic
kernel. -/
theorem rowL2_projectionFrame_diff_le
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0)
    {Mrow Cq : ℝ} (hMrow0 : 0 ≤ Mrow) (hCq0 : 0 ≤ Cq)
    (hrow : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow)
    (hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |truncatedDifferenceKernel D N s w z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cq)
    (hQrow : ∀ z : Phase,
      (∫⁻ z' : Phase, ENNReal.ofReal |truncatedDifferenceKernel D N s z z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cq) (z : Phase) :
    rowL2 (vlasovMeasure f 0)
        (fun z z' => exactCoulombProjectionKernel D N s t' z z' -
          exactCoulombProjectionKernel D N s t z z') z ≤ 2 * Cq * Mrow := by
  have hT0 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hσ0 : 0 < σ := D.base.hσ0
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  let CPd : ℝ := 2 * CP / softCutoffScale σ N
  have hCPd0 : 0 ≤ CPd := by dsimp [CPd]; positivity
  have hPmQ : Measurable (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) := by
    have h1 : Measurable (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
    have h2 : Measurable (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
    unfold qKernelD
    exact h1.sub h2
  have hQbP : ∀ z z', |qKernelD D N s t t' z z'| ≤ CPd := by
    intro z z'
    have h1 := hCP N hN1 s hs t' ht' z z'
    have h2 := hCP N hN1 s hs t ht z z'
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h1 h2
    dsimp only [qKernelD]
    have hCPd_eq : CPd = CP * (softCutoffScale σ N)⁻¹ +
        CP * (softCutoffScale σ N)⁻¹ := by
      dsimp [CPd]; rw [div_eq_mul_inv]; ring
    linarith [hsub, h1, h2, hCPd_eq]
  have hPmQu : Measurable (Function.uncurry (qKernelD D N s t t')) := by
    change Measurable (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
    exact hPmQ
  have hQmU : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [truncatedDifferenceKernel_eq_projectionDifferenceKernel]
    exact m14_projectionDifferenceKernel_measurable hf hΦ hT0 hχ hσ0 (by omega : 1 < N) hs
  obtain ⟨CQsup, hCQsup0, hCQsupb⟩ :=
    m14_projectionDifferenceKernel_bound hf hΦ hT0 hχ hσ0 (by omega : 1 < N)
  have hQsup : ∀ w z', |truncatedDifferenceKernel D N s w z'| ≤ CQsup := by
    intro w z'
    rw [truncatedDifferenceKernel_eq_projectionDifferenceKernel]
    exact hCQsupb s hs w z'
  -- pointwise row `L²` bound for `qKernelD`
  have hrow_point : ∀ w : Phase, rowL2 (vlasovMeasure f 0) (qKernelD D N s t t') w ≤ Mrow := by
    intro w
    have hbdd : BddAbove (Set.range fun n : ℕ =>
        rowL2 (vlasovMeasure f 0) (qKernelD D N s t t')
          (TopologicalSpace.denseSeq Phase n)) := by
      refine ⟨CPd, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact rowL2_le_of_abs_le hPmQu hCPd0 hQbP _
    have hcont : Continuous (fun w : Phase =>
        rowL2 (vlasovMeasure f 0) (qKernelD D N s t t') w) :=
      continuous_rowL2_of_continuous_bounded (μ := vlasovMeasure f 0)
        (qKernelD_contDiff_phase D hs ht ht').continuous hQbP
    have hle := rowL2_le_rowSupD (μ := vlasovMeasure f 0) hbdd hcont w
    have hrow' : SoftGrad.rowSupD (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow := by
      simpa [rowSupL2] using hrow
    exact hle.trans hrow'
  have hQrow_real := real_integral_abs_row_le_of_lintegral (μ := vlasovMeasure f 0)
    hQmU hCq0 hQrow
  have hQcol_real := real_integral_abs_col_le_of_lintegral (μ := vlasovMeasure f 0)
    hQmU hCq0 hQcol
  have h1 := rowL2_kernelComposition_le (μ := vlasovMeasure f 0) hPmQu hQmU
    hCPd0 hCQsup0 hCq0 hMrow0 hQbP hQsup hrow_point hQrow_real hQcol_real z
  have h2 := rowL2_transposed_kernelComposition_le (μ := vlasovMeasure f 0) hPmQu hQmU
    hCPd0 hCQsup0 hCq0 hMrow0 hQbP hQsup hrow_point hQcol_real z
  -- write the frame difference as a sum and use `L²` Minkowski
  have hunf := exactCoulombProjectionKernel_diff_eq_frame D hN hs ht ht'
  rw [hunf]
  let f1 : Phase → ℝ := fun z' =>
    kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
      (truncatedDifferenceKernel D N s) z z'
  let f2 : Phase → ℝ := fun z' =>
    kernelComposition (vlasovMeasure f 0)
      (transposedKernel (truncatedDifferenceKernel D N s))
      (qKernelD D N s t t') z z'
  have hf1m : Measurable f1 := by
    have h := measurable_kernelComposition (μ := vlasovMeasure f 0)
      (P := qKernelD D N s t t') (Q := truncatedDifferenceKernel D N s) hPmQu hQmU
    exact h.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)
  have hf2m : Measurable f2 := by
    let K : Phase × Phase → ℝ := fun p =>
      truncatedDifferenceKernel D N s p.2 z * qKernelD D N s t t' p.2 p.1
    have hKm : Measurable K := by
      have h1 : Measurable (fun p : Phase × Phase =>
          truncatedDifferenceKernel D N s p.2 z) := by
        have h := hQmU.comp ((measurable_snd (α := Phase) (β := Phase)).prodMk
          (measurable_const : Measurable fun _ : Phase × Phase => z))
        simpa [Function.uncurry, Function.comp_def] using h
      have h2 : Measurable (fun p : Phase × Phase =>
          qKernelD D N s t t' p.2 p.1) := by
        have h := hPmQu.comp ((measurable_snd (α := Phase) (β := Phase)).prodMk measurable_fst)
        simpa [Function.uncurry, Function.comp_def] using h
      exact h1.mul h2
    have hmeas := (StronglyMeasurable.integral_prod_right' (ν := vlasovMeasure f 0)
      hKm.stronglyMeasurable).measurable
    convert hmeas using 1
    funext z'
    unfold f2 kernelComposition transposedKernel
    rfl
  have hMF : 0 ≤ CPd * CQsup := mul_nonneg hCPd0 hCQsup0
  have hf1b : ∀ z', |f1 z'| ≤ CPd * CQsup := by
    intro z'
    exact abs_kernelComposition_le (μ := vlasovMeasure f 0)
      (P := qKernelD D N s t t') (Q := truncatedDifferenceKernel D N s) hPmQu hQmU
      hCPd0 hCQsup0 hQbP hQsup z z'
  have hf2b : ∀ z', |f2 z'| ≤ CQsup * CPd := by
    intro z'
    have hf2eq : f2 z' = ∫ w : Phase,
        truncatedDifferenceKernel D N s w z * qKernelD D N s t t' w z' ∂(vlasovMeasure f 0) := by
      unfold f2 kernelComposition transposedKernel
      rfl
    rw [hf2eq]
    have hint_abs : Integrable (fun w : Phase =>
        |truncatedDifferenceKernel D N s w z * qKernelD D N s t t' w z'|) (vlasovMeasure f 0) := by
      have hms : Measurable (fun w : Phase =>
          |truncatedDifferenceKernel D N s w z * qKernelD D N s t t' w z'|) := by
        have hq : Measurable (fun w : Phase => truncatedDifferenceKernel D N s w z) := by
          have h := hQmU.comp ((measurable_id (α := Phase)).prodMk
            (measurable_const : Measurable fun _ : Phase => z))
          simpa [Function.uncurry, Function.comp_def] using h
        have hp : Measurable (fun w : Phase => qKernelD D N s t t' w z') := by
          have h := hPmQu.comp ((measurable_id (α := Phase)).prodMk
            (measurable_const : Measurable fun _ : Phase => z'))
          simpa [Function.uncurry, Function.comp_def] using h
        exact (hq.mul hp).abs
      refine integrable_of_bounded_prob (C := CQsup * CPd) hms (mul_nonneg hCQsup0 hCPd0)
        (fun w => ?_)
      rw [abs_abs, abs_mul]
      exact mul_le_mul (hQsup w z) (hQbP w z') (abs_nonneg _) hCQsup0
    have hint_const : Integrable (fun _w : Phase => CQsup * CPd) (vlasovMeasure f 0) :=
      integrable_const _
    calc |∫ w : Phase, truncatedDifferenceKernel D N s w z *
          qKernelD D N s t t' w z' ∂(vlasovMeasure f 0)|
        ≤ ∫ w : Phase, |truncatedDifferenceKernel D N s w z *
            qKernelD D N s t t' w z'| ∂(vlasovMeasure f 0) := abs_integral_le_integral_abs
      _ ≤ ∫ _w : Phase, CQsup * CPd ∂(vlasovMeasure f 0) := by
          refine integral_mono hint_abs hint_const (fun w => ?_)
          rw [abs_mul]
          exact mul_le_mul (hQsup w z) (hQbP w z') (abs_nonneg _) hCQsup0
      _ = CQsup * CPd := by simp [integral_const, probReal_univ]
  have hmink := sqrt_integral_add_sq_le (μ := vlasovMeasure f 0) hf1m hf2m
    hMF (mul_nonneg hCQsup0 hCPd0) hf1b hf2b
  have hrow1 : Real.sqrt (∫ z' : Phase, (f1 z') ^ 2 ∂(vlasovMeasure f 0)) ≤ Cq * Mrow := by
    simpa [f1, rowL2] using h1
  have hrow2 : Real.sqrt (∫ z' : Phase, (f2 z') ^ 2 ∂(vlasovMeasure f 0)) ≤ Cq * Mrow := by
    simpa [f2, rowL2] using h2
  have hsum_eq : (fun z' : Phase => f1 z' + f2 z') =
      fun z' => kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
          (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (qKernelD D N s t t') z z' := rfl
  change Real.sqrt (∫ z' : Phase,
      (kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
          (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (qKernelD D N s t t') z z') ^ 2 ∂(vlasovMeasure f 0)) ≤ 2 * Cq * Mrow
  calc Real.sqrt (∫ z' : Phase,
        (kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
            (truncatedDifferenceKernel D N s) z z' +
          kernelComposition (vlasovMeasure f 0)
            (transposedKernel (truncatedDifferenceKernel D N s))
            (qKernelD D N s t t') z z') ^ 2 ∂(vlasovMeasure f 0))
      = Real.sqrt (∫ z' : Phase, (f1 z' + f2 z') ^ 2 ∂(vlasovMeasure f 0)) := by rfl
    _ ≤ Real.sqrt (∫ z' : Phase, (f1 z') ^ 2 ∂(vlasovMeasure f 0)) +
          Real.sqrt (∫ z' : Phase, (f2 z') ^ 2 ∂(vlasovMeasure f 0)) := hmink
    _ ≤ Cq * Mrow + Cq * Mrow := add_le_add hrow1 hrow2
    _ = 2 * Cq * Mrow := by ring

end RieszChaos.ProofsB.M2PairFourth
