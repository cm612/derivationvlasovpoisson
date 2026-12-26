module

public import RieszChaos.ProofsB.ECFullEnvelope
public import RieszChaos.ProofsB.EcSCont
public import RieszChaos.ProofsB.EcSQuadMeas
public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece
public import RieszChaos.ProofsB.ExactCoulombIdentityDiagonal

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

/-- The truncated quadratic pair average at terminal time `t` and initial
time `s`, as a function of the configuration. -/
noncomputable def truncQuadPairAvg
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) : Config N → ℝ :=
  fun Z => pairKernelAverage
    (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z

/-- Explicit fourth-moment increment hypothesis for the truncated quadratic
pair average.  Constants and the `∀ᶠ N` quantifier are those of the target
`ExactCoulombTruncatedQuadraticSupBound`, and the increment bound has the
`L⁴` dyadic shape `(C d √ℓ)^4 (t' - t)^2` consumed by
`dyadic_terminal_sup_lintegral_le`. -/
def TruncatedQuadraticFourthMomentIncrement
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
      (∫ Z : Config N,
          ((truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4)
          ∂(productLaw f s N))
        ≤ (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
            (t' - t) ^ 2

/-- ENNReal/lintegral form of the same increment hypothesis, stated directly
in the shape consumed by `dyadic_terminal_sup_lintegral_le`. -/
def TruncatedQuadraticFourthMomentIncrementLIntegral
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
      (∫⁻ Z : Config N,
          ENNReal.ofReal
            ((truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4)
          ∂(productLaw f s N))
        ≤ ENNReal.ofReal
            ((C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 4 *
              (t' - t) ^ 2)

lemma pairKernelAverage_sub_kernel_local {N : ℕ}
    (P Q : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage P Z - pairKernelAverage Q Z =
      pairKernelAverage (fun z z' => P z z' - Q z z') Z := by
  unfold pairKernelAverage
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

lemma truncQuadPairAvg_sub {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ) (Z : Config N) :
    truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z =
      pairKernelAverage (fun z z' : Phase =>
        exactCoulombBackwardTruncatedQuadraticKernel D N s t' z z' -
          exactCoulombBackwardTruncatedQuadraticKernel D N s t z z') Z := by
  rw [truncQuadPairAvg, truncQuadPairAvg]
  exact pairKernelAverage_sub_kernel_local _ _ Z

/-- At equal initial and terminal times the truncated quadratic pair average
vanishes identically. -/
lemma truncQuadPairAvg_self_zero
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hsT0 : s ∈ softTimeInterval T0) (Z : Config N) :
    truncQuadPairAvg D N s s Z = 0 := by
  have hPdiag : ∀ z z' : Phase, D.ops.Pkernel N s s z z' = 0 :=
    ec_Pkernel_diagonal_zero D hN hsT0
  have hQ : ∀ z z' : Phase,
      exactCoulombBackwardTruncatedQuadraticKernel D N s s z z' = 0 := by
    intro z z'
    unfold exactCoulombBackwardTruncatedQuadraticKernel
      exactCoulombBackwardQuadraticKernelOf kernelComposition
    have h1 : (fun w : Phase =>
        D.ops.Pkernel N s s (D.Φ 0 s z) (D.Φ 0 s w) *
          exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w z') =
        fun _ => 0 := by
      funext w
      rw [hPdiag]
      ring
    have h2 : (fun w : Phase =>
        transposedKernel (exactCoulombBackwardQTruncated
            (σ := σ) (χ := χ) (f := f) N s) z w *
          (fun w w' => D.ops.Pkernel N s s (D.Φ 0 s w) (D.Φ 0 s w')) w z') =
        fun _ => 0 := by
      funext w
      unfold transposedKernel
      dsimp only
      rw [hPdiag]
      ring
    rw [h1, h2]
    simp
  unfold truncQuadPairAvg pairKernelAverage
  simp [hQ]

/-- Measurability in the configuration of the truncated quadratic pair
average at each fixed terminal time. -/
lemma measurable_truncQuadPairAvg
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hsT0 : s ∈ softTimeInterval T0) (htT0 : t ∈ softTimeInterval T0) :
    Measurable (truncQuadPairAvg D N s t) :=
  EcS.ecs_quad_pair_meas D hN hsT0 htT0

/-- Continuity of the truncated quadratic pair average in the terminal time. -/
lemma continuousOn_truncQuadPairAvg
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    ContinuousOn (fun t => truncQuadPairAvg D N s t Z) (Set.Icc s T) :=
  EcS.ecs_quad_pair_cont D hTpos hT hN hsT Z

/-- The fourth power of an increment of the truncated quadratic pair average
is integrable under the product law. -/
lemma integrable_truncQuadPairAvg_diff_pow_four
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hsT0 : s ∈ softTimeInterval T0)
    (htT0 : t ∈ softTimeInterval T0) (ht'T0 : t' ∈ softTimeInterval T0) :
    Integrable (fun Z : Config N =>
        ((truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4))
      (productLaw f s N) := by
  haveI hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hsT0
  haveI hprob : IsProbabilityMeasure (productLaw f s N) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure f s)
    infer_instance
  obtain ⟨Ct, hCt0, hCtb⟩ :=
    bounded_exactCoulombBackwardTruncatedQuadraticKernel D hN hsT0 htT0
  obtain ⟨Ct', hCt'0, hCt'b⟩ :=
    bounded_exactCoulombBackwardTruncatedQuadraticKernel D hN hsT0 ht'T0
  have hm_t : Measurable (truncQuadPairAvg D N s t) :=
    measurable_truncQuadPairAvg D hN hsT0 htT0
  have hm_t' : Measurable (truncQuadPairAvg D N s t') :=
    measurable_truncQuadPairAvg D hN hsT0 ht'T0
  have hbound_t : ∀ Z : Config N, |truncQuadPairAvg D N s t Z| ≤ (N : ℝ) * Ct := by
    intro Z
    exact pairKernelAverage_abs_le (N := N)
      (P := exactCoulombBackwardTruncatedQuadraticKernel D N s t) hCtb Z
  have hbound_t' : ∀ Z : Config N, |truncQuadPairAvg D N s t' Z| ≤ (N : ℝ) * Ct' := by
    intro Z
    exact pairKernelAverage_abs_le (N := N)
      (P := exactCoulombBackwardTruncatedQuadraticKernel D N s t') hCt'b Z
  let C0 : ℝ := (N : ℝ) * (Ct + Ct')
  have hC00 : 0 ≤ C0 := by
    dsimp [C0]
    exact mul_nonneg (Nat.cast_nonneg N) (add_nonneg hCt0 hCt'0)
  have hbound : ∀ Z : Config N,
      |truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z| ≤ C0 := by
    intro Z
    have htri := abs_sub (truncQuadPairAvg D N s t' Z)
      (truncQuadPairAvg D N s t Z)
    have hsum : (N : ℝ) * Ct' + (N : ℝ) * Ct = C0 := by
      dsimp [C0]
      ring
    linarith [htri, hbound_t' Z, hbound_t Z, hsum]
  have hmeas : Measurable (fun Z : Config N =>
      ((truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4)) :=
    (hm_t'.sub hm_t).pow_const 4
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C0 ^ 4)
    (Filter.Eventually.of_forall fun Z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hbound Z) 4

/-- Conversion from the real-integral fourth-moment increment bound to the
`ENNReal`-valued lintegral shape used by `dyadic_terminal_sup_lintegral_le`. -/
lemma lintegral_fourth_increment_le_of_real
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hsT0 : s ∈ softTimeInterval T0)
    (htT0 : t ∈ softTimeInterval T0) (ht'T0 : t' ∈ softTimeInterval T0)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hreal : (∫ Z : Config N,
        ((truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4)
        ∂(productLaw f s N)) ≤ R) :
    (∫⁻ Z : Config N,
        ENNReal.ofReal
          ((truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4)
        ∂(productLaw f s N)) ≤ ENNReal.ofReal R := by
  have hInt := integrable_truncQuadPairAvg_diff_pow_four D hN hsT0 htT0 ht'T0
  have hnonneg : ∀ Z : Config N,
      0 ≤ (truncQuadPairAvg D N s t' Z - truncQuadPairAvg D N s t Z) ^ 4 :=
    fun Z => by positivity
  have hconv := (ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall hnonneg)).symm
  rw [hconv]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The real-integral hypothesis implies its lintegral form. -/
theorem lintegralFourthMomentIncrement_of_realFourthMoment
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (h4 : TruncatedQuadraticFourthMomentIncrement D T) :
    TruncatedQuadraticFourthMomentIncrementLIntegral D T := by
  rcases h4 with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, ?_⟩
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

end RieszChaos.ProofsB.E4TruncSup
