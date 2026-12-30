module

public import RieszChaos.ProofsB.M2FourthPair.PhysAux
public import RieszChaos.Soft.Trajectory
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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

lemma rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

set_option maxHeartbeats 790000 in
/-- **Fourth-moment increment bound for the truncated quadratic pair average**:
the concrete estimate consumed by the `L⁴` dyadic chaining assembly. -/
theorem truncatedQuadraticFourthMomentIncrement_proved
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        (∫ Z : Config N,
            ((pairKernelAverage
                (exactCoulombBackwardTruncatedQuadraticKernel D N s t') Z -
              pairKernelAverage
                (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) ^ 4)
            ∂(productLaw f s N))
          ≤ (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
              (t' - t) ^ 2 := by
  have hT00 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hσ0 : 0 < σ := D.base.hσ0
  have hσ6 : σ < 1 / 6 := D.base.hσ
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  obtain ⟨Cr, hCr0, hrowN⟩ := eq_softgrad_row_Pkernel D hTpos hT
  obtain ⟨Cqr, hCqr0, hCqrN⟩ :=
    m14_projectionDifferenceKernel_row_lintegral (χ := χ) (f := f) (Φ := D.Φ)
      (σ := σ) hσ0 hσ6 hχ hT00 hf hΦ
  obtain ⟨Cqc, hCqc0, hCqcN⟩ :=
    m14_projectionDifferenceKernel_column_lintegral (χ := χ) (f := f) (Φ := D.Φ)
      (σ := σ) hσ0 hσ6 hχ hT00 hf hΦ
  let Cq : ℝ := max Cqr Cqc
  have hCq0 : 0 ≤ Cq := le_trans hCqr0 (le_max_left _ _)
  have hCqr_le : Cqr ≤ Cq := le_max_left _ _
  have hCqc_le : Cqc ≤ Cq := le_max_right _ _
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  let L0 : ℝ := 4 * CP * Cq
  have hL00 : 0 ≤ L0 := by dsimp [L0]; positivity
  let B0 : ℝ := 2 * Cr * Cq
  have hB00 : 0 ≤ B0 := by dsimp [B0]; positivity
  let X : ℝ := 400 * B0 ^ 4 + 200 * L0 ^ 2 * B0 ^ 2
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  let C : ℝ := X ^ (1 / 4 : ℝ)
  have hC0 : 0 ≤ C := Real.rpow_nonneg hX0 _
  have hC4 : C ^ 4 = X := rpow_quarter_pow_four hX0
  -- eventual analytic facts
  have hℓ_tend : Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop :=
    tendsto_softLogScale_atTop hσ0
  have hℓ_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ softLogScale σ N :=
    hℓ_tend.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  have hpow_tend : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 - 3 * σ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by nlinarith : 0 < 1 / 2 - 3 * σ)).comp
      tendsto_natCast_atTop_atTop
  have hpow_le1 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 / 2 - 3 * σ) : ℝ) ≤ 1 :=
    hpow_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine ⟨C, hC0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2, hrowN, hℓ_ge1, hpow_le1] with N hN2 hrowN' hℓ1 hpow1
  intro s hs t ht t' ht'
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
  have ht'T0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, ht'.2.trans hT⟩
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨le_trans hs.1 ht.1, ht.2⟩
  have ht'Icc : t' ∈ Set.Icc (0 : ℝ) T :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, ht'.2⟩
  have hΔ0 : 0 ≤ t' - t := sub_nonneg.mpr ht'.1
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT00
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT00 D.frame hsT0
  have hlog0 : 0 ≤ Real.log (1 / softCutoffScale σ N) :=
    log_one_div_softCutoffScale_nonneg hσ0 hN1
  let Llog : ℝ := 1 + Real.log (1 / softCutoffScale σ N)
  have hLlog0 : 0 ≤ Llog := by dsimp [Llog]; linarith
  have hLlog1 : 1 ≤ Llog := by dsimp [Llog]; linarith
  let d : ℝ := softCutoffScale σ N
  let m : ℝ := min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt (softCutoffScale σ N))
  have hm0 : 0 ≤ m := by
    dsimp [m]
    exact le_min (Real.sqrt_nonneg _) (div_nonneg hΔ0 (Real.sqrt_nonneg _))
  let Mrow : ℝ := Cr * min (Real.sqrt ((t' - t) * Llog))
    ((t' - t) / Real.sqrt (softCutoffScale σ N))
  have hMrow0 : 0 ≤ Mrow := by
    dsimp [Mrow]
    refine mul_nonneg hCr0 (le_min (Real.sqrt_nonneg _)
      (div_nonneg hΔ0 (Real.sqrt_nonneg _)))
  have hrow_s : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow := by
    have h := hrowN' s hs t ht t' ht'
    simpa [Mrow, Llog] using h
  have hmin_le : min (Real.sqrt ((t' - t) * Llog))
      ((t' - t) / Real.sqrt (softCutoffScale σ N)) ≤ Real.sqrt Llog * m := by
    have h := min_sqrt_mul_le (Δ := t' - t) (L := Llog) (d := softCutoffScale σ N)
      hΔ0 hLlog0 hdpos (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hLlog1)
    simpa [m] using h
  have hMrow_le : Mrow ≤ Cr * Real.sqrt Llog * m := by
    calc Mrow = Cr * min (Real.sqrt ((t' - t) * Llog))
          ((t' - t) / Real.sqrt (softCutoffScale σ N)) := rfl
      _ ≤ Cr * (Real.sqrt Llog * m) :=
          mul_le_mul_of_nonneg_left hmin_le hCr0
      _ = Cr * Real.sqrt Llog * m := by ring
  let Cqd : ℝ := Cq * d
  have hCqd0 : 0 ≤ Cqd := by dsimp [Cqd, d]; positivity
  have hQrow : ∀ z : Phase,
      (∫⁻ z' : Phase, ENNReal.ofReal |truncatedDifferenceKernel D N s z z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cqd := by
    intro z
    rw [truncatedDifferenceKernel_eq_projectionDifferenceKernel]
    have hEq : (fun z' : Phase => ENNReal.ofReal
        |projectionDifferenceKernel χ f D.Φ σ N s z z'|) =
        fun z' : Phase => ‖projectionDifferenceKernel χ f D.Φ σ N s z z'‖ₑ := by
      funext z'; rw [Real.eNorm_eq_ofReal_abs]
    rw [hEq]
    have h := hCqrN N hN2 s hsT0 z
    have hmul : Cqr * softCutoffScale σ N ≤ Cqd := by
      dsimp [Cqd]
      exact mul_le_mul_of_nonneg_right hCqr_le hdpos.le
    exact h.trans (ENNReal.ofReal_le_ofReal hmul)
  have hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |truncatedDifferenceKernel D N s w z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cqd := by
    intro z'
    rw [truncatedDifferenceKernel_eq_projectionDifferenceKernel]
    have hEq : (fun w : Phase => ENNReal.ofReal
        |projectionDifferenceKernel χ f D.Φ σ N s w z'|) =
        fun w : Phase => ‖projectionDifferenceKernel χ f D.Φ σ N s w z'‖ₑ := by
      funext w; rw [Real.eNorm_eq_ofReal_abs]
    rw [hEq]
    have h := hCqcN N hN2 s hsT0 z'
    have hmul : Cqc * softCutoffScale σ N ≤ Cqd := by
      dsimp [Cqd]
      exact mul_le_mul_of_nonneg_right hCqc_le hdpos.le
    exact h.trans (ENNReal.ofReal_le_ofReal hmul)
  let B : ℝ := B0 * d * Real.sqrt Llog * m
  have hB0' : 0 ≤ B := by dsimp [B]; positivity
  -- Hilbert–Schmidt and row bounds for the fixed-frame increment
  have hFm : Measurable (Function.uncurry (fun z z' : Phase =>
      exactCoulombProjectionKernel D N s t' z z' -
        exactCoulombProjectionKernel D N s t z z')) := by
    have h1 := measurable_exactCoulombProjectionKernel D hN1 hsT0 ht'T0
    have h2 := measurable_exactCoulombProjectionKernel D hN1 hsT0 htT0
    exact h1.sub h2
  have hK_F : kernelHSSq (vlasovMeasure f 0)
      (fun z z' => exactCoulombProjectionKernel D N s t' z z' -
        exactCoulombProjectionKernel D N s t z z') ≤ B ^ 2 := by
    have hHS := kernelHSSq_projectionFrame_diff_le D hN2 hsT0 htT0 ht'T0
      hMrow0 hCqd0 hrow_s hQcol hQrow
    have hle : 2 * Mrow * Cqd ≤ B := by
      calc 2 * Mrow * Cqd ≤ 2 * (Cr * Real.sqrt Llog * m) * Cqd := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMrow_le (by norm_num)) hCqd0
        _ = B := by
            dsimp [B, Cqd, d, B0]
            ring
    calc kernelHSSq (vlasovMeasure f 0) _ ≤ (2 * Mrow * Cqd) ^ 2 := hHS
      _ ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  have hrowF : ∀ z : Phase, rowL2 (vlasovMeasure f 0)
      (fun z z' => exactCoulombProjectionKernel D N s t' z z' -
        exactCoulombProjectionKernel D N s t z z') z ≤ B := by
    intro z
    have hrow := rowL2_projectionFrame_diff_le D hN2 hsT0 htT0 ht'T0
      hMrow0 hCqd0 hrow_s hQcol hQrow z
    have hle : 2 * Cqd * Mrow ≤ B := by
      calc 2 * Cqd * Mrow ≤ 2 * Cqd * (Cr * Real.sqrt Llog * m) :=
            mul_le_mul_of_nonneg_left hMrow_le (by positivity)
        _ = B := by
            dsimp [B, Cqd, d, B0]
            ring
    exact hrow.trans hle
  -- uniform pointwise bound for the fixed-frame increment
  have hQbP : ∀ z z', |qKernelD D N s t t' z z'| ≤ 2 * CP / softCutoffScale σ N := by
    intro z z'
    have h1 := hCP N hN1 s hsT0 t' ht'T0 z z'
    have h2 := hCP N hN1 s hsT0 t htT0 z z'
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h1 h2
    dsimp only [qKernelD]
    have heq : 2 * CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ +
        CP * (softCutoffScale σ N)⁻¹ := by rw [div_eq_mul_inv]; ring
    linarith [hsub, h1, h2, heq]
  have hPmQ' : Measurable (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) := by
    have h1 : Measurable (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hsT0 t' ht'T0).continuous.measurable
    have h2 : Measurable (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hsT0 t htT0).continuous.measurable
    unfold qKernelD
    exact h1.sub h2
  have hPmQu : Measurable (Function.uncurry (qKernelD D N s t t')) := by
    change Measurable (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
    exact hPmQ'
  have hQmU : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [truncatedDifferenceKernel_eq_projectionDifferenceKernel]
    exact m14_projectionDifferenceKernel_measurable hf hΦ hT00 hχ hσ0 (by omega : 1 < N) hsT0
  have hFb_uniform : ∀ z z',
      |exactCoulombProjectionKernel D N s t' z z' -
        exactCoulombProjectionKernel D N s t z z'| ≤ L0 := by
    intro z z'
    have hFeq := exactCoulombProjectionKernel_diff_eq_frame D hN2 hsT0 htT0 ht'T0
    rw [show exactCoulombProjectionKernel D N s t' z z' -
        exactCoulombProjectionKernel D N s t z z' =
        kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
            (truncatedDifferenceKernel D N s) z z' +
          kernelComposition (vlasovMeasure f 0)
            (transposedKernel (truncatedDifferenceKernel D N s))
            (qKernelD D N s t t') z z' from
      congrFun (congrFun hFeq z) z']
    have hCPd0 : 0 ≤ 2 * CP / softCutoffScale σ N := by positivity
    have h1 := abs_kernelComposition_le_of_lintegral_col
      (μ := vlasovMeasure f 0) hPmQu hQmU hCPd0 hCqd0
      hQbP hQcol z z'
    have hQtm : Measurable (Function.uncurry
        (transposedKernel (truncatedDifferenceKernel D N s))) := by
      have hfun : Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s)) =
          (Function.uncurry (truncatedDifferenceKernel D N s)) ∘ Prod.swap := by
        funext p; rfl
      rw [hfun]
      exact hQmU.comp measurable_swap
    have hQrow' : ∀ z : Phase,
        (∫⁻ w : Phase, ENNReal.ofReal
          |transposedKernel (truncatedDifferenceKernel D N s) z w|
          ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal Cqd := by
      intro z
      simpa [transposedKernel] using hQcol z
    have h2 := abs_kernelComposition_le_of_lintegral_row
      (μ := vlasovMeasure f 0) hQtm hPmQu hCqd0 hCPd0 hQbP hQrow' z z'
    have hprod_eq : (2 * CP / softCutoffScale σ N) * Cqd = 2 * CP * Cq := by
      dsimp [Cqd, d]
      field_simp [hdpos.ne']
    have hprod_eq2 : Cqd * (2 * CP / softCutoffScale σ N) = 2 * CP * Cq := by
      dsimp [Cqd, d]
      field_simp [hdpos.ne']
    calc
      |kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
            (truncatedDifferenceKernel D N s) z z' +
          kernelComposition (vlasovMeasure f 0)
            (transposedKernel (truncatedDifferenceKernel D N s))
            (qKernelD D N s t t') z z'|
          ≤ |kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
                (truncatedDifferenceKernel D N s) z z'| +
              |kernelComposition (vlasovMeasure f 0)
                (transposedKernel (truncatedDifferenceKernel D N s))
                (qKernelD D N s t t') z z'| := by exact abs_add_le _ _
        _ ≤ (2 * CP / softCutoffScale σ N) * Cqd +
              Cqd * (2 * CP / softCutoffScale σ N) := add_le_add h1 h2
        _ = L0 := by
            rw [hprod_eq, hprod_eq2]
            dsimp [L0]; ring
  -- the physical increment kernel and its properties
  let Kt : Phase → Phase → ℝ := exactCoulombBackwardTruncatedQuadraticKernel D N s t
  let Kt' : Phase → Phase → ℝ := exactCoulombBackwardTruncatedQuadraticKernel D N s t'
  let H : Phase → Phase → ℝ := fun z z' => Kt' z z' - Kt z z'
  have hKt_m : Measurable (Function.uncurry Kt) :=
    measurable_exactCoulombBackwardTruncatedQuadraticKernel D hN1 hsT0 htT0
  have hKtp_m : Measurable (Function.uncurry Kt') :=
    measurable_exactCoulombBackwardTruncatedQuadraticKernel D hN1 hsT0 ht'T0
  have hHm : Measurable (Function.uncurry H) := hKtp_m.sub hKt_m
  have hH_pull : H = fun z z' =>
      (fun a b : Phase => exactCoulombProjectionKernel D N s t' a b -
        exactCoulombProjectionKernel D N s t a b) (D.Φ 0 s z) (D.Φ 0 s z') := by
    funext z z'
    dsimp only [H, Kt, Kt']
    rw [exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D hT hN1 hs ht'Icc z z',
      exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D hT hN1 hs htIcc z z']
  have hFb_pull : ∀ z z',
      |(fun a b : Phase => exactCoulombProjectionKernel D N s t' a b -
        exactCoulombProjectionKernel D N s t a b) (D.Φ 0 s z) (D.Φ 0 s z')| ≤ L0 :=
    fun z z' => hFb_uniform _ _
  have hHb : ∀ z z', |H z z'| ≤ L0 := by
    intro z z'
    rw [hH_pull]
    exact hFb_pull z z'
  let F : Phase → Phase → ℝ := fun z z' =>
    exactCoulombProjectionKernel D N s t' z z' -
      exactCoulombProjectionKernel D N s t z z'
  have hK_H : kernelHSSq (vlasovMeasure f s) H ≤ B ^ 2 := by
    have hpull : kernelHSSq (vlasovMeasure f s)
        (fun z z' => F (D.Φ 0 s z) (D.Φ 0 s z')) = kernelHSSq (vlasovMeasure f 0) F :=
      kernelHSSq_pullback_backward_eq D hsT0 hFm hFb_uniform
    have hHeq : H = fun z z' => F (D.Φ 0 s z) (D.Φ 0 s z') := hH_pull
    rw [hHeq, hpull]
    exact hK_F
  have hJ_H : (∫ x : Phase,
      (∫ z : Phase, (H x z) ^ 2 ∂(vlasovMeasure f s)) ^ 2
      ∂(vlasovMeasure f s)) ≤ B ^ 4 := by
    have hpull := rowSq_pullback_backward_eq D hsT0 hFm (C := L0) hFb_uniform
    have hJ_le := rowSq_integral_le_of_hs_row (μ := vlasovMeasure f 0)
      hFm hL00 hFb_uniform hB0' hK_F hrowF
    have hHeq : H = fun z z' => F (D.Φ 0 s z) (D.Φ 0 s z') := hH_pull
    calc
      (∫ x : Phase, (∫ z : Phase, (H x z) ^ 2 ∂(vlasovMeasure f s)) ^ 2
          ∂(vlasovMeasure f s))
        = (∫ x : Phase, (∫ z : Phase,
              (F (D.Φ 0 s x) (D.Φ 0 s z)) ^ 2 ∂(vlasovMeasure f s)) ^ 2
              ∂(vlasovMeasure f s)) := by rw [hHeq]
      _ = (∫ x : Phase, (∫ z : Phase, (F x z) ^ 2 ∂(vlasovMeasure f 0)) ^ 2
              ∂(vlasovMeasure f 0)) := hpull
      _ ≤ B ^ 4 := hJ_le
  obtain ⟨C1, hC10, hC1b⟩ :=
    bounded_exactCoulombBackwardTruncatedQuadraticKernel D hN1 hsT0 ht'T0
  obtain ⟨C2, hC20, hC2b⟩ :=
    bounded_exactCoulombBackwardTruncatedQuadraticKernel D hN1 hsT0 htT0
  have hHcent : IsSeparatelyCentred (vlasovMeasure f s) H :=
    isSeparatelyCentred_sub_kernel (μ := vlasovMeasure f s)
      hKtp_m hKt_m hC10 hC20 hC1b hC2b
      (isSeparatelyCentred_pullback_quadratic D hN1 hsT0 ht'T0)
      (isSeparatelyCentred_pullback_quadratic D hN1 hsT0 htT0)
  have hfour := pairKernelAverage_fourth_le (μ := vlasovMeasure f s) (H := H)
    hHm hHcent hL00 hHb N hN1
  -- rewrite the increment as the pair average of the difference kernel
  have hsub_eq : ∀ Z : Config N,
      pairKernelAverage Kt' Z - pairKernelAverage Kt Z = pairKernelAverage H Z := by
    intro Z
    exact pairKernelAverage_sub_kernel Kt' Kt Z
  have hint_eq : (∫ Z : Config N,
        ((pairKernelAverage Kt' Z - pairKernelAverage Kt Z) ^ 4)
        ∂(productLaw f s N))
      = ∫ Z : Config N, (pairKernelAverage H Z) ^ 4
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) := by
    rw [show productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) from rfl]
    apply integral_congr_ae
    filter_upwards with Z
    rw [hsub_eq Z]
  have hJ_le : 100 * (∫ x : Phase,
        (∫ z : Phase, (H x z) ^ 2 ∂(vlasovMeasure f s)) ^ 2
        ∂(vlasovMeasure f s)) ≤ 100 * B ^ 4 :=
    mul_le_mul_of_nonneg_left hJ_H (by norm_num)
  have hfour' : (∫ Z : Config N, (pairKernelAverage H Z) ^ 4
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s))
      ≤ 100 * (∫ x : Phase,
          (∫ z : Phase, (H x z) ^ 2 ∂(vlasovMeasure f s)) ^ 2
          ∂(vlasovMeasure f s)) +
        100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 *
          kernelHSSq (vlasovMeasure f s) H := hfour
  -- scalar final estimate
  have hℓ0 : 0 ≤ softLogScale σ N := le_trans zero_le_one hℓ1
  have hLlog_le : Llog ≤ 2 * softLogScale σ N := by
    have hℓ1log : 1 ≤ Real.log (1 / softCutoffScale σ N) := hℓ1
    dsimp [Llog, softLogScale]; linarith
  have hsqrtLlog4 : (Real.sqrt Llog) ^ (4 : ℕ) = Llog ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hLlog0]
  have hpow4_le : (m ^ 2) ^ 2 ≤ (t' - t) ^ 2 := by
    have hm_sq : m ^ 2 ≤ t' - t := by
      dsimp [m]
      calc (min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2
          ≤ (Real.sqrt (t' - t)) ^ 2 := by
            apply pow_le_pow_left₀ hm0
            exact min_le_left _ _
        _ = t' - t := Real.sq_sqrt hΔ0
    exact pow_le_pow_left₀ (sq_nonneg m) hm_sq 2
  have hLlog_sq_le : Llog ^ 2 ≤ 4 * (softLogScale σ N) ^ 2 := by
    have := pow_le_pow_left₀ hLlog0 hLlog_le 2
    nlinarith [this]
  have hB4_le : B ^ 4 ≤ 4 * B0 ^ 4 * d ^ 4 *
      (softLogScale σ N) ^ 2 * (t' - t) ^ 2 := by
    have hBeq : B ^ 4 = B0 ^ 4 * d ^ 4 * Llog ^ 2 * m ^ 4 := by
      dsimp [B]
      rw [show (B0 * d * Real.sqrt Llog * m) ^ 4 =
          B0 ^ 4 * d ^ 4 * (Real.sqrt Llog) ^ 4 * m ^ 4 by ring]
      rw [hsqrtLlog4]
    rw [hBeq]
    have hm4 : m ^ 4 ≤ (t' - t) ^ 2 := by
      rw [show m ^ 4 = (m ^ 2) ^ 2 by ring]
      exact hpow4_le
    have h1 : B0 ^ 4 * d ^ 4 * Llog ^ 2 * m ^ 4 ≤
        B0 ^ 4 * d ^ 4 * Llog ^ 2 * (t' - t) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hm4 (by positivity)
    have h2 : B0 ^ 4 * d ^ 4 * Llog ^ 2 * (t' - t) ^ 2 ≤
        B0 ^ 4 * d ^ 4 * (4 * (softLogScale σ N) ^ 2) * (t' - t) ^ 2 := by
      have hcoef : 0 ≤ B0 ^ 4 * d ^ 4 := by positivity
      calc B0 ^ 4 * d ^ 4 * Llog ^ 2 * (t' - t) ^ 2
          = (B0 ^ 4 * d ^ 4) * (Llog ^ 2 * (t' - t) ^ 2) := by ring
        _ ≤ (B0 ^ 4 * d ^ 4) * ((4 * (softLogScale σ N) ^ 2) * (t' - t) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hcoef
            exact mul_le_mul_of_nonneg_right hLlog_sq_le (sq_nonneg _)
        _ = B0 ^ 4 * d ^ 4 * (4 * (softLogScale σ N) ^ 2) * (t' - t) ^ 2 := by ring
    have h3 : B0 ^ 4 * d ^ 4 * (4 * (softLogScale σ N) ^ 2) * (t' - t) ^ 2 =
        4 * B0 ^ 4 * d ^ 4 * (softLogScale σ N) ^ 2 * (t' - t) ^ 2 := by ring
    exact h1.trans (h2.trans_eq h3)
  have hm_sq_div : m ^ 2 ≤ (t' - t) ^ 2 / d := by
    have hle : m ≤ (t' - t) / Real.sqrt d := by
      dsimp [m, d]
      exact min_le_right _ _
    have hsqrtd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    calc m ^ 2 ≤ ((t' - t) / Real.sqrt d) ^ 2 :=
          pow_le_pow_left₀ hm0 hle 2
      _ = (t' - t) ^ 2 / d := by
          rw [div_pow, Real.sq_sqrt hdpos.le]
  have hB2_le : B ^ 2 ≤ 2 * B0 ^ 2 * d * softLogScale σ N * (t' - t) ^ 2 := by
    have hBeq : B ^ 2 = B0 ^ 2 * d ^ 2 * Llog * m ^ 2 := by
      dsimp [B]
      rw [show (B0 * d * Real.sqrt Llog * m) ^ 2 =
          B0 ^ 2 * d ^ 2 * (Real.sqrt Llog) ^ 2 * m ^ 2 by ring]
      rw [Real.sq_sqrt hLlog0]
    rw [hBeq]
    have h1 : B0 ^ 2 * d ^ 2 * Llog * m ^ 2 ≤
        B0 ^ 2 * d ^ 2 * Llog * ((t' - t) ^ 2 / d) := by
      exact mul_le_mul_of_nonneg_left hm_sq_div (by positivity)
    have h2 : B0 ^ 2 * d ^ 2 * Llog * ((t' - t) ^ 2 / d) =
        B0 ^ 2 * d * Llog * (t' - t) ^ 2 := by
      field_simp [hdpos.ne']
    have h3 : B0 ^ 2 * d * Llog * (t' - t) ^ 2 ≤
        2 * B0 ^ 2 * d * softLogScale σ N * (t' - t) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left hLlog_le (by positivity : 0 ≤ B0 ^ 2 * d)
      nlinarith
    exact h1.trans (h2.symm ▸ h3)
  have hpow_eq : (N : ℝ) ^ (-(1 / 2 : ℝ)) =
      (softCutoffScale σ N) ^ 3 * (N : ℝ) ^ (-(1 / 2 - 3 * σ) : ℝ) := by
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hd3 : (softCutoffScale σ N) ^ 3 = (N : ℝ) ^ (-(3 * σ)) := by
      dsimp [softCutoffScale]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNposR.le]
      congr 1
      ring
    rw [hd3]
    rw [← Real.rpow_add hNposR]
    congr 1
    ring
  have hNpow_le_ell : (N : ℝ) ^ (-(1 / 2 - 3 * σ) : ℝ) ≤ softLogScale σ N :=
    le_trans hpow1 hℓ1
  have hsecond_le : 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 * B ^ 2 ≤
      200 * L0 ^ 2 * B0 ^ 2 * d ^ 4 * (softLogScale σ N) ^ 2 * (t' - t) ^ 2 := by
    have hBnonneg : 0 ≤ B ^ 2 := sq_nonneg B
    have hstep1 : 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 * B ^ 2 ≤
        100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 *
          (2 * B0 ^ 2 * d * softLogScale σ N * (t' - t) ^ 2) := by
      refine mul_le_mul_of_nonneg_left hB2_le ?_
      positivity
    have hstep2 : 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 *
          (2 * B0 ^ 2 * d * softLogScale σ N * (t' - t) ^ 2) =
        200 * L0 ^ 2 * B0 ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * d *
          softLogScale σ N * (t' - t) ^ 2 := by ring
    rw [hstep2] at hstep1
    have hNile : (N : ℝ) ^ (-(1 / 2 : ℝ)) * d ≤ d ^ 4 * softLogScale σ N := by
      rw [hpow_eq]
      have hd0' : 0 ≤ d := hdpos.le
      have hd3nonneg : 0 ≤ d ^ 3 := by positivity
      have h1 : d ^ 3 * (N : ℝ) ^ (-(1 / 2 - 3 * σ) : ℝ) * d ≤
          d ^ 3 * softLogScale σ N * d := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNpow_le_ell hd3nonneg) hd0'
      have hdeq : d ^ 3 * softLogScale σ N * d = d ^ 4 * softLogScale σ N := by ring
      rwa [hdeq] at h1
    have hstep3 : 200 * L0 ^ 2 * B0 ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * d *
          softLogScale σ N * (t' - t) ^ 2 ≤
        200 * L0 ^ 2 * B0 ^ 2 * (d ^ 4 * softLogScale σ N) *
          softLogScale σ N * (t' - t) ^ 2 := by
      have hcore : (N : ℝ) ^ (-(1 / 2 : ℝ)) * d * softLogScale σ N ≤
          (d ^ 4 * softLogScale σ N) * softLogScale σ N := by
        calc (N : ℝ) ^ (-(1 / 2 : ℝ)) * d * softLogScale σ N
            = ((N : ℝ) ^ (-(1 / 2 : ℝ)) * d) * softLogScale σ N := by ring
          _ ≤ (d ^ 4 * softLogScale σ N) * softLogScale σ N :=
              mul_le_mul_of_nonneg_right hNile hℓ0
      have hcoef : 0 ≤ 200 * L0 ^ 2 * B0 ^ 2 := by positivity
      calc 200 * L0 ^ 2 * B0 ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * d *
            softLogScale σ N * (t' - t) ^ 2
          = (200 * L0 ^ 2 * B0 ^ 2) *
              (((N : ℝ) ^ (-(1 / 2 : ℝ)) * d * softLogScale σ N) *
                (t' - t) ^ 2) := by ring
        _ ≤ (200 * L0 ^ 2 * B0 ^ 2) *
              (((d ^ 4 * softLogScale σ N) * softLogScale σ N) *
                (t' - t) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hcoef
            exact mul_le_mul_of_nonneg_right hcore (sq_nonneg _)
        _ = 200 * L0 ^ 2 * B0 ^ 2 * (d ^ 4 * softLogScale σ N) *
              softLogScale σ N * (t' - t) ^ 2 := by ring
    refine hstep1.trans (hstep3.trans_eq ?_)
    ring
  have htarget_eq : (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
        (t' - t) ^ 2 =
      X * d ^ 4 * (softLogScale σ N) ^ 2 * (t' - t) ^ 2 := by
    have hsqrt4 : (Real.sqrt (softLogScale σ N)) ^ (4 : ℕ) =
        (softLogScale σ N) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hℓ0]
    dsimp [C, X]
    rw [show (X ^ (1 / 4 : ℝ) * softCutoffScale σ N *
        Real.sqrt (softLogScale σ N)) ^ 4 =
        (X ^ (1 / 4 : ℝ)) ^ 4 * (softCutoffScale σ N) ^ 4 *
          (Real.sqrt (softLogScale σ N)) ^ 4 by ring]
    rw [rpow_quarter_pow_four hX0, hsqrt4]
  have hsum_le : 100 * B ^ 4 + 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 * B ^ 2 ≤
      (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
        (t' - t) ^ 2 := by
    rw [htarget_eq]
    have hXeq : X = 400 * B0 ^ 4 + 200 * L0 ^ 2 * B0 ^ 2 := rfl
    have h1 : 100 * B ^ 4 ≤ 100 * (4 * B0 ^ 4 * d ^ 4 *
        (softLogScale σ N) ^ 2 * (t' - t) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hB4_le (by norm_num)
    have h2 : 200 * L0 ^ 2 * B0 ^ 2 * d ^ 4 * (softLogScale σ N) ^ 2 *
        (t' - t) ^ 2 ≤ (200 * L0 ^ 2 * B0 ^ 2) * (d ^ 4 *
        (softLogScale σ N) ^ 2 * (t' - t) ^ 2) := by
      have : 200 * L0 ^ 2 * B0 ^ 2 * d ^ 4 * (softLogScale σ N) ^ 2 *
          (t' - t) ^ 2 = (200 * L0 ^ 2 * B0 ^ 2) *
            (d ^ 4 * (softLogScale σ N) ^ 2 * (t' - t) ^ 2) := by ring
      rw [this]
    have h2' := le_trans hsecond_le h2
    calc 100 * B ^ 4 + 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 * B ^ 2
        ≤ 100 * (4 * B0 ^ 4 * d ^ 4 * (softLogScale σ N) ^ 2 * (t' - t) ^ 2) +
            (200 * L0 ^ 2 * B0 ^ 2) * (d ^ 4 *
              (softLogScale σ N) ^ 2 * (t' - t) ^ 2) := add_le_add h1 h2'
      _ = (400 * B0 ^ 4 + 200 * L0 ^ 2 * B0 ^ 2) * (d ^ 4 *
            (softLogScale σ N) ^ 2 * (t' - t) ^ 2) := by ring
      _ = X * d ^ 4 * (softLogScale σ N) ^ 2 * (t' - t) ^ 2 := by rw [hXeq]; ring
  calc (∫ Z : Config N,
        ((pairKernelAverage
            (exactCoulombBackwardTruncatedQuadraticKernel D N s t') Z -
          pairKernelAverage
            (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) ^ 4)
        ∂(productLaw f s N))
      = ∫ Z : Config N, (pairKernelAverage H Z) ^ 4
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) := hint_eq
    _ ≤ 100 * (∫ x : Phase,
          (∫ z : Phase, (H x z) ^ 2 ∂(vlasovMeasure f s)) ^ 2
          ∂(vlasovMeasure f s)) +
        100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 *
          kernelHSSq (vlasovMeasure f s) H := hfour'
    _ ≤ 100 * B ^ 4 + 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 * B ^ 2 := by
        have hKmul : 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 *
            kernelHSSq (vlasovMeasure f s) H ≤
            100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 * B ^ 2 := by
          refine mul_le_mul_of_nonneg_left hK_H ?_
          positivity
        linarith [hJ_le, hKmul]
    _ ≤ (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
          (t' - t) ^ 2 := by
        have : 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 * B ^ 2 =
            100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L0 ^ 2 * B ^ 2 := rfl
        linarith [hsum_le]


end RieszChaos.ProofsB.M2PairFourth
