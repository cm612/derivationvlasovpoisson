module

public import RieszChaos.ProofsB.E4TruncSup.Defs
public import RieszChaos.ProofsB.E4TruncSup.L4Chain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal

namespace RieszChaos.ProofsB.E4TruncSup

open RieszChaos RieszChaos.ProofsB

/-- Assembly step from an `ENNReal` fourth-moment increment bound of the
truncated quadratic pair average, with the exact L4 shape
`(C d √ℓ)^4 (t' - t)^2`, to the `L¹` terminal-supremum bound of
`ExactCoulombTruncatedQuadraticSupBound`. -/
theorem exactCoulombTruncatedQuadraticSupBound_of_lintegral_bound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {C : ℝ} (hC0 : 0 ≤ C)
    (h4 : ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        (∫⁻ Z : Config N,
            ENNReal.ofReal
              ((truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4)
            ∂(productLaw f s N))
          ≤ ENNReal.ofReal
              ((C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
                (t' - t) ^ 2)) :
    ExactCoulombTruncatedQuadraticSupBound D T := by
  refine ⟨16 * Real.sqrt T * C, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg T)) hC0
  · filter_upwards [h4, Filter.eventually_ge_atTop 2] with N h4N hN2
    intro s hs
    have hN1 : 1 ≤ N := by omega
    have hsT : s ≤ T := hs.2
    have hT0 : 0 < T0 := D.base.hT0
    have hf : SoftProfileCoulomb T0 f := D.base.limiting
    have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
    haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
      soft_isProbabilityMeasure hf hT0 D.frame hsT0
    haveI hprob : IsProbabilityMeasure (productLaw f s N) := by
      change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure f s)
      infer_instance
    let E : Config N → ℝ → ℝ := fun Z t => truncQuadPairAvg D N s t Z
    have hzero : ∀ Z : Config N, E Z s = 0 := by
      intro Z
      exact truncQuadPairAvg_self_zero D hN1 hsT0 Z
    have hcont : ∀ Z : Config N,
        ContinuousOn (fun t => E Z t) (Set.Icc s T) := by
      intro Z
      exact continuousOn_truncQuadPairAvg D hTpos hT hN1 hs Z
    have hmeas : ∀ t ∈ Set.Icc s T, Measurable (fun Z : Config N => E Z t) := by
      intro t ht
      have htT0 : t ∈ softTimeInterval T0 :=
        ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
      exact measurable_truncQuadPairAvg D hN1 hsT0 htT0
    let A : ℝ := C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)
    have hA0 : 0 ≤ A :=
      mul_nonneg (mul_nonneg hC0 (softCutoffScale_nonneg σ N)) (Real.sqrt_nonneg _)
    have hinc : ∀ t t' : ℝ, s ≤ t → t ≤ t' → t' ≤ T →
        (∫⁻ Z : Config N, ENNReal.ofReal ((E Z t' - E Z t) ^ 4)
            ∂(productLaw f s N)) ≤
          ENNReal.ofReal (A ^ 4 * (t' - t) ^ 2) := by
      intro t t' hst htt' ht'T
      have htI : t ∈ Set.Icc s T := ⟨hst, htt'.trans ht'T⟩
      have ht'J : t' ∈ Set.Icc t T := ⟨htt', ht'T⟩
      have h := h4N s hs t htI t' ht'J
      simpa only [E, A] using h
    have hchain := M2L4.dyadic_terminal_sup_lintegral_le (X := Config N)
      (μ := productLaw f s N) E hsT hA0 hzero hcont hmeas hinc
    have hchain' : (∫⁻ Z : Config N,
        sSup (Set.range fun t : Set.Icc s T =>
          ENNReal.ofReal
            |pairKernelAverage
              (exactCoulombBackwardTruncatedQuadraticKernel D N s t.1) Z|)
        ∂(productLaw f s N)) ≤
        ENNReal.ofReal (16 * A * Real.sqrt (T - s)) := by
      simpa only [E, truncQuadPairAvg] using hchain
    refine le_trans hchain' ?_
    apply ENNReal.ofReal_le_ofReal
    have hsqrt_le : Real.sqrt (T - s) ≤ Real.sqrt T := by
      apply Real.sqrt_le_sqrt
      linarith [hs.1]
    have h16A0 : 0 ≤ 16 * A := mul_nonneg (by norm_num) hA0
    have hstep : 16 * A * Real.sqrt (T - s) ≤ 16 * A * Real.sqrt T :=
      mul_le_mul_of_nonneg_left hsqrt_le h16A0
    refine hstep.trans_eq ?_
    dsimp [A]
    ring

/-- The conditional truncated quadratic supremum bound, taking the explicit
real-integral fourth-moment increment hypothesis. -/
theorem exactCoulombTruncatedQuadraticSupBound_of_fourthMoment
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (h4 : TruncatedQuadraticFourthMomentIncrement D T) :
    ExactCoulombTruncatedQuadraticSupBound D T := by
  rcases h4 with ⟨C, hC0, hC⟩
  refine exactCoulombTruncatedQuadraticSupBound_of_lintegral_bound D hTpos hT hC0 ?_
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with N hCN hN1
  intro s hs t ht t' ht'
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have htT0 : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'T0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  have hR0 : 0 ≤ (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
      (t' - t) ^ 2 := by
    have hCd : 0 ≤ C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) :=
      mul_nonneg (mul_nonneg hC0 (softCutoffScale_nonneg σ N)) (Real.sqrt_nonneg _)
    positivity
  exact lintegral_fourth_increment_le_of_real D hN1 hsT0 htT0 ht'T0 hR0
    (hCN s hs t ht t' ht')

/-- The conditional truncated quadratic supremum bound, taking the explicit
`ENNReal` lintegral fourth-moment increment hypothesis directly. -/
theorem exactCoulombTruncatedQuadraticSupBound_of_lintegralFourthMoment
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (h4 : TruncatedQuadraticFourthMomentIncrementLIntegral D T) :
    ExactCoulombTruncatedQuadraticSupBound D T := by
  rcases h4 with ⟨C, hC0, hC⟩
  exact exactCoulombTruncatedQuadraticSupBound_of_lintegral_bound D hTpos hT hC0 hC

end RieszChaos.ProofsB.E4TruncSup
