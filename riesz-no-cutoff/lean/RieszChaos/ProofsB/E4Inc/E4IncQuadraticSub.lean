module

public import RieszChaos.ProofsB.E4Inc.E4IncIncrementDecompBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- A bounded measurable real function is integrable for a probability measure. -/
private lemma integrable_of_bounded_prob {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : Phase → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ := by
  refine Integrable.of_bound hg.aestronglyMeasurable |C| ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact le_trans (hC x) (le_abs_self C)

/-- A bounded measurable product on the product probability measure is integrable. -/
private lemma integrable_prod_mul_of_bounded {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ) :
    Integrable (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) (μ.prod μ) := by
  haveI : IsProbabilityMeasure (μ.prod μ) := inferInstance
  refine Integrable.of_bound (hP.mul hQ).aestronglyMeasurable (|CP| * |CQ|) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (le_trans (hPb p.1 p.2) (le_abs_self CP))
    (le_trans (hQb p.1 p.2) (le_abs_self CQ)) (abs_nonneg _) (abs_nonneg _)

/-- Subtraction linearity of the kernel pairing in its first argument. -/
lemma kernelPairing_sub_left {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P₁ P₂ Q : Phase → Phase → ℝ}
    (hP₁ : Measurable (Function.uncurry P₁)) (hP₂ : Measurable (Function.uncurry P₂))
    (hQ : Measurable (Function.uncurry Q))
    {C₁ C₂ CQ : ℝ} (h₁ : ∀ z z', |P₁ z z'| ≤ C₁) (h₂ : ∀ z z', |P₂ z z'| ≤ C₂)
    (hQb : ∀ z z', |Q z z'| ≤ CQ) :
    kernelPairing μ P₁ Q - kernelPairing μ P₂ Q =
      kernelPairing μ (fun z z' => P₁ z z' - P₂ z z') Q := by
  have hP₁P₂m : Measurable (Function.uncurry (fun z z' => P₁ z z' - P₂ z z')) := by
    have hfun : Function.uncurry (fun z z' => P₁ z z' - P₂ z z') =
        (Function.uncurry P₁) - (Function.uncurry P₂) := rfl
    rw [hfun]
    exact hP₁.sub hP₂
  have hI₁ := integrable_prod_mul_of_bounded (μ := μ) hP₁ hQ h₁ hQb
  have hI₂ := integrable_prod_mul_of_bounded (μ := μ) hP₂ hQ h₂ hQb
  have hI₃ := integrable_prod_mul_of_bounded (μ := μ) hP₁P₂m hQ (fun z z' => by
    calc |P₁ z z' - P₂ z z'| ≤ |P₁ z z'| + |P₂ z z'| := abs_sub _ _
      _ ≤ C₁ + C₂ := add_le_add (h₁ z z') (h₂ z z')) hQb
  have hslice₁ : ∀ z, Integrable (fun z' => P₁ z z' * Q z z') μ := by
    intro z
    refine integrable_of_bounded_prob (C := |C₁| * |CQ|) ?_ (fun z' => ?_)
    · exact (hP₁.comp (measurable_const.prodMk measurable_id)).mul
        (hQ.comp (measurable_const.prodMk measurable_id))
    · calc |P₁ z z' * Q z z'| = |P₁ z z'| * |Q z z'| := abs_mul _ _
        _ ≤ |C₁| * |CQ| := mul_le_mul (le_trans (h₁ z z') (le_abs_self C₁))
            (le_trans (hQb z z') (le_abs_self CQ)) (abs_nonneg _) (abs_nonneg _)
  have hslice₂ : ∀ z, Integrable (fun z' => P₂ z z' * Q z z') μ := by
    intro z
    refine integrable_of_bounded_prob (C := |C₂| * |CQ|) ?_ (fun z' => ?_)
    · exact (hP₂.comp (measurable_const.prodMk measurable_id)).mul
        (hQ.comp (measurable_const.prodMk measurable_id))
    · calc |P₂ z z' * Q z z'| = |P₂ z z'| * |Q z z'| := abs_mul _ _
        _ ≤ |C₂| * |CQ| := mul_le_mul (le_trans (h₂ z z') (le_abs_self C₂))
            (le_trans (hQb z z') (le_abs_self CQ)) (abs_nonneg _) (abs_nonneg _)
  have hinner : ∀ z : Phase,
      (∫ z' : Phase, P₁ z z' * Q z z' ∂μ) -
          ∫ z' : Phase, P₂ z z' * Q z z' ∂μ =
        ∫ z' : Phase, (P₁ z z' - P₂ z z') * Q z z' ∂μ := by
    intro z
    rw [← integral_sub (hslice₁ z) (hslice₂ z)]
    apply integral_congr_ae
    filter_upwards with z'
    ring
  unfold kernelPairing
  rw [← integral_sub hI₁.integral_prod_left hI₂.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with z
  exact hinner z

/-- Subtraction linearity of kernel composition in its first argument. -/
private lemma kernelComposition_sub_left {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P₁ P₂ Q : Phase → Phase → ℝ}
    (hP₁ : Measurable (Function.uncurry P₁)) (hP₂ : Measurable (Function.uncurry P₂))
    (hQ : Measurable (Function.uncurry Q))
    {C₁ C₂ CQ : ℝ} (h₁ : ∀ z z', |P₁ z z'| ≤ C₁) (h₂ : ∀ z z', |P₂ z z'| ≤ C₂)
    (hQb : ∀ z z', |Q z z'| ≤ CQ) (z z' : Phase) :
    kernelComposition μ P₁ Q z z' - kernelComposition μ P₂ Q z z' =
      kernelComposition μ (fun x y => P₁ x y - P₂ x y) Q z z' := by
  have hslice₁ : Integrable (fun w : Phase => P₁ z w * Q w z') μ := by
    refine integrable_of_bounded_prob (C := |C₁| * |CQ|) ?_ (fun w => ?_)
    · exact (hP₁.comp (measurable_const.prodMk measurable_id)).mul
        (hQ.comp (measurable_id.prodMk measurable_const))
    · calc |P₁ z w * Q w z'| = |P₁ z w| * |Q w z'| := abs_mul _ _
        _ ≤ |C₁| * |CQ| := mul_le_mul (le_trans (h₁ z w) (le_abs_self C₁))
            (le_trans (hQb w z') (le_abs_self CQ)) (abs_nonneg _) (abs_nonneg _)
  have hslice₂ : Integrable (fun w : Phase => P₂ z w * Q w z') μ := by
    refine integrable_of_bounded_prob (C := |C₂| * |CQ|) ?_ (fun w => ?_)
    · exact (hP₂.comp (measurable_const.prodMk measurable_id)).mul
        (hQ.comp (measurable_id.prodMk measurable_const))
    · calc |P₂ z w * Q w z'| = |P₂ z w| * |Q w z'| := abs_mul _ _
        _ ≤ |C₂| * |CQ| := mul_le_mul (le_trans (h₂ z w) (le_abs_self C₂))
            (le_trans (hQb w z') (le_abs_self CQ)) (abs_nonneg _) (abs_nonneg _)
  unfold kernelComposition
  rw [← integral_sub hslice₁ hslice₂]
  apply integral_congr_ae
  filter_upwards with w
  ring

/-- Subtraction linearity of kernel composition in its second argument. -/
private lemma kernelComposition_sub_right_e4 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q₁ Q₂ : Phase → Phase → ℝ}
    (hP : Measurable (Function.uncurry P))
    (hQ₁ : Measurable (Function.uncurry Q₁)) (hQ₂ : Measurable (Function.uncurry Q₂))
    {CP C₁ C₂ : ℝ} (hPb : ∀ z z', |P z z'| ≤ CP) (h₁ : ∀ z z', |Q₁ z z'| ≤ C₁)
    (h₂ : ∀ z z', |Q₂ z z'| ≤ C₂) (z z' : Phase) :
    kernelComposition μ P Q₁ z z' - kernelComposition μ P Q₂ z z' =
      kernelComposition μ P (fun x y => Q₁ x y - Q₂ x y) z z' := by
  have hslice₁ : Integrable (fun w : Phase => P z w * Q₁ w z') μ := by
    refine integrable_of_bounded_prob (C := |CP| * |C₁|) ?_ (fun w => ?_)
    · exact (hP.comp (measurable_const.prodMk measurable_id)).mul
        (hQ₁.comp (measurable_id.prodMk measurable_const))
    · calc |P z w * Q₁ w z'| = |P z w| * |Q₁ w z'| := abs_mul _ _
        _ ≤ |CP| * |C₁| := mul_le_mul (le_trans (hPb z w) (le_abs_self CP))
            (le_trans (h₁ w z') (le_abs_self C₁)) (abs_nonneg _) (abs_nonneg _)
  have hslice₂ : Integrable (fun w : Phase => P z w * Q₂ w z') μ := by
    refine integrable_of_bounded_prob (C := |CP| * |C₂|) ?_ (fun w => ?_)
    · exact (hP.comp (measurable_const.prodMk measurable_id)).mul
        (hQ₂.comp (measurable_id.prodMk measurable_const))
    · calc |P z w * Q₂ w z'| = |P z w| * |Q₂ w z'| := abs_mul _ _
        _ ≤ |CP| * |C₂| := mul_le_mul (le_trans (hPb z w) (le_abs_self CP))
            (le_trans (h₂ w z') (le_abs_self C₂)) (abs_nonneg _) (abs_nonneg _)
  unfold kernelComposition
  rw [← integral_sub hslice₁ hslice₂]
  apply integral_congr_ae
  filter_upwards with w
  ring

lemma exactCoulombPhysicalKernel_contDiff
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {t s : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) :=
  contDiff_physKernel_phase D hs ht

private lemma measurable_physKernel_uncurry
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {t s : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z')) := by
  exact (exactCoulombPhysicalKernel_contDiff D hs ht).continuous.measurable

private lemma exists_exactCoulombBackwardQTruncated_bound
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase,
      |exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s z z'| ≤ C := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  let C : ℝ := Bψ * (2 * (exactTruncationScale N) ^ (-2 : ℝ)) +
    Bψ * (2 * (softCutoffScale σ N) ^ (-2 : ℝ))
  refine ⟨C, by positivity, fun z z' => ?_⟩
  have h1 := abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs ha hCρ0 hρs hBψ0 hψs hρint z z'
  have h2 := abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs hd hCρ0 hρs hBψ0 hψs hρint z z'
  calc |exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s z z'|
      = |regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s z z' -
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z'| := rfl
    _ ≤ |regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s z z'| +
          |regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z'| := abs_sub _ _
    _ ≤ C := by dsimp [C]; linarith

private lemma exactCoulombBackwardTruncatedQuadraticKernel_apply
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) (z z' : Phase) :
    exactCoulombBackwardTruncatedQuadraticKernel D N s t z z' =
      kernelComposition (vlasovMeasure f s)
          (fun x y : Phase => exactCoulombPhysicalKernel D N t s x y)
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
        kernelComposition (vlasovMeasure f s)
          (transposedKernel
            (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
          (fun x y : Phase => exactCoulombPhysicalKernel D N t s x y) z z' := by
  rfl

/-- The quadratic-kernel increment: difference of the truncated backward
quadratic kernels at `t'` and `t`, linear in `Q = P_{s,t'} - P_{s,t}`. -/
lemma exactCoulombBackwardTruncatedQuadraticKernel_sub
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0)
    (z z' : Phase) :
    exactCoulombBackwardTruncatedQuadraticKernel D N s t' z z' -
        exactCoulombBackwardTruncatedQuadraticKernel D N s t z z' =
      kernelComposition (vlasovMeasure f s) (physIncrementKernel D N s t t')
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
        kernelComposition (vlasovMeasure f s)
          (transposedKernel
            (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
          (physIncrementKernel D N s t t') z z' := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := inferInstance
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    rw [← hmap]
    infer_instance
  let μs := vlasovMeasure f s
  let P₁ : Phase → Phase → ℝ := fun x y => exactCoulombPhysicalKernel D N t' s x y
  let P₂ : Phase → Phase → ℝ := fun x y => exactCoulombPhysicalKernel D N t s x y
  let R : Phase → Phase → ℝ :=
    exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hCPd : ∀ x y : Phase, |exactCoulombPhysicalKernel D N t' s x y| ≤
      CP / softCutoffScale σ N := by
    intro x y
    have h := hCP N hN s hs t' ht' (D.Φ 0 s x) (D.Φ 0 s y)
    simpa [exactCoulombPhysicalKernel, div_eq_mul_inv] using h
  have hCPd2 : ∀ x y : Phase, |exactCoulombPhysicalKernel D N t s x y| ≤
      CP / softCutoffScale σ N := by
    intro x y
    have h := hCP N hN s hs t ht (D.Φ 0 s x) (D.Φ 0 s y)
    simpa [exactCoulombPhysicalKernel, div_eq_mul_inv] using h
  obtain ⟨CR, hCR0, hCR⟩ := exists_exactCoulombBackwardQTruncated_bound D hN hs
  have hRmeas : Measurable (Function.uncurry R) := by
    have h1 := measurable_regularisedLinearisedKernel_soft (χ := χ) hχ hf hs
      (exactTruncationScale_pos hNpos).le
    have h2 := measurable_regularisedLinearisedKernel_soft (χ := χ) hχ hf hs hd0.le
    have hsub : Measurable (fun p : Phase × Phase =>
        regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2 -
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2) := h1.sub h2
    unfold R exactCoulombBackwardQTruncated Function.uncurry
    exact hsub
  have hRTmeas : Measurable (Function.uncurry (transposedKernel R)) := by
    have hcomp := hRmeas.comp measurable_swap
    have hfun : Function.uncurry (transposedKernel R) =
        (Function.uncurry R) ∘ Prod.swap := by
      funext p
      rfl
    rwa [hfun]
  have hP₁m : Measurable (Function.uncurry P₁) := measurable_physKernel_uncurry D hs ht'
  have hP₂m : Measurable (Function.uncurry P₂) := measurable_physKernel_uncurry D hs ht
  have hRsub : (fun x y : Phase => P₁ x y - P₂ x y) = physIncrementKernel D N s t t' := by
    funext x y
    rfl
  have hA := kernelComposition_sub_left (μ := μs)
      (P₁ := P₁) (P₂ := P₂) (Q := R) hP₁m hP₂m hRmeas hCPd hCPd2
      (fun x y => hCR x y) z z'
  have hB := kernelComposition_sub_right_e4 (μ := μs)
      (P := transposedKernel R) (Q₁ := P₁) (Q₂ := P₂) hRTmeas hP₁m hP₂m
      (fun x y => hCR y x) hCPd hCPd2 z z'
  rw [exactCoulombBackwardTruncatedQuadraticKernel_apply D N hs ht' z z',
    exactCoulombBackwardTruncatedQuadraticKernel_apply D N hs ht z z']
  calc
    (kernelComposition μs P₁ R z z' +
        kernelComposition μs (transposedKernel R) P₁ z z') -
      (kernelComposition μs P₂ R z z' +
        kernelComposition μs (transposedKernel R) P₂ z z')
        = (kernelComposition μs P₁ R z z' - kernelComposition μs P₂ R z z') +
            (kernelComposition μs (transposedKernel R) P₁ z z' -
              kernelComposition μs (transposedKernel R) P₂ z z') := by ring
    _ = kernelComposition μs (fun x y => P₁ x y - P₂ x y) R z z' +
          kernelComposition μs (transposedKernel R) (fun x y => P₁ x y - P₂ x y) z z' := by
            rw [hA, hB]
    _ = kernelComposition (vlasovMeasure f s) (physIncrementKernel D N s t t')
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
        kernelComposition (vlasovMeasure f s)
          (transposedKernel
            (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
          (physIncrementKernel D N s t t') z z' := by
            rw [show (fun x y : Phase => P₁ x y - P₂ x y) = physIncrementKernel D N s t t' from
              hRsub]

end RieszChaos.ProofsB.E4Inc
