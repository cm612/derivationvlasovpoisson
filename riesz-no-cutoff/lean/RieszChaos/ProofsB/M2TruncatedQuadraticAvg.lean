module

public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece
public import RieszChaos.ProofsB.M2L2Minkowski
public import RieszChaos.ProofsB.ECM1SmoothKernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

section KernelAlgebra

/-- Integrability of a bounded measurable function on a probability measure. -/
lemma integrable_of_bounded_measurable_prob {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : Phase → ℝ} (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

lemma isSeparatelyCentred_transposedKernel {μ : Measure Phase}
    {Q : Phase → Phase → ℝ} (hQ : IsSeparatelyCentredKernel μ Q) :
    IsSeparatelyCentredKernel μ (transposedKernel Q) := by
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · simpa [transposedKernel] using hQ.2 z
  · simpa [transposedKernel] using hQ.1 z'

lemma isSeparatelyCentred_add_kernel {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hP : IsSeparatelyCentredKernel μ P) (hQ : IsSeparatelyCentredKernel μ Q) :
    IsSeparatelyCentredKernel μ (fun z z' => P z z' + Q z z') := by
  constructor
  · intro z
    have hm1 : Measurable (fun z' : Phase => P z z') :=
      hPm.comp (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun z' : Phase => Q z z') :=
      hQm.comp (measurable_const.prodMk measurable_id)
    have i1 : Integrable (fun z' : Phase => P z z') μ :=
      integrable_of_bounded_measurable_prob hm1 hCP (fun z' => hPb z z')
    have i2 : Integrable (fun z' : Phase => Q z z') μ :=
      integrable_of_bounded_measurable_prob hm2 hCQ (fun z' => hQb z z')
    have hfun : (fun z' : Phase => P z z' + Q z z') =
        fun z' : Phase => P z z' + Q z z' := rfl
    rw [hfun, integral_add i1 i2, hP.1 z, hQ.1 z]
    ring
  · intro z'
    have hm1 : Measurable (fun z : Phase => P z z') :=
      hPm.comp (measurable_id.prodMk measurable_const)
    have hm2 : Measurable (fun z : Phase => Q z z') :=
      hQm.comp (measurable_id.prodMk measurable_const)
    have i1 : Integrable (fun z : Phase => P z z') μ :=
      integrable_of_bounded_measurable_prob hm1 hCP (fun z => hPb z z')
    have i2 : Integrable (fun z : Phase => Q z z') μ :=
      integrable_of_bounded_measurable_prob hm2 hCQ (fun z => hQb z z')
    rw [integral_add i1 i2, hP.2 z', hQ.2 z']
    ring

lemma isSeparatelyCentred_sub_kernel {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hP : IsSeparatelyCentredKernel μ P) (hQ : IsSeparatelyCentredKernel μ Q) :
    IsSeparatelyCentredKernel μ (fun z z' => P z z' - Q z z') := by
  constructor
  · intro z
    have hm1 : Measurable (fun z' : Phase => P z z') :=
      hPm.comp (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun z' : Phase => Q z z') :=
      hQm.comp (measurable_const.prodMk measurable_id)
    have i1 : Integrable (fun z' : Phase => P z z') μ :=
      integrable_of_bounded_measurable_prob hm1 hCP (fun z' => hPb z z')
    have i2 : Integrable (fun z' : Phase => Q z z') μ :=
      integrable_of_bounded_measurable_prob hm2 hCQ (fun z' => hQb z z')
    rw [integral_sub i1 i2, hP.1 z, hQ.1 z]
    ring
  · intro z'
    have hm1 : Measurable (fun z : Phase => P z z') :=
      hPm.comp (measurable_id.prodMk measurable_const)
    have hm2 : Measurable (fun z : Phase => Q z z') :=
      hQm.comp (measurable_id.prodMk measurable_const)
    have i1 : Integrable (fun z : Phase => P z z') μ :=
      integrable_of_bounded_measurable_prob hm1 hCP (fun z => hPb z z')
    have i2 : Integrable (fun z : Phase => Q z z') μ :=
      integrable_of_bounded_measurable_prob hm2 hCQ (fun z => hQb z z')
    rw [integral_sub i1 i2, hP.2 z', hQ.2 z']
    ring

/-- A composition of bounded measurable separately centred kernels on a
probability measure is again separately centred. -/
lemma isSeparatelyCentred_kernelComposition {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hP : IsSeparatelyCentredKernel μ P) (hQ : IsSeparatelyCentredKernel μ Q) :
    IsSeparatelyCentredKernel μ (kernelComposition μ P Q) := by
  constructor
  · intro z
    -- integrate the second variable
    have hint : Integrable (Function.uncurry (fun z' w : Phase => P z w * Q w z'))
        (μ.prod μ) := by
      refine Integrable.of_bound ?_ (CP * CQ) (Filter.Eventually.of_forall fun p => ?_)
      · have hm1 : Measurable (fun p : Phase × Phase => P z p.2) :=
          hPm.comp (measurable_const.prodMk measurable_snd)
        have hm2 : Measurable (fun p : Phase × Phase => Q p.2 p.1) :=
          hQm.comp (measurable_snd.prodMk measurable_fst)
        exact (hm1.mul hm2).aestronglyMeasurable
      · rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hPb z p.2) (hQb p.2 p.1) (abs_nonneg _) hCP
    have hswap := integral_integral_swap hint
    calc ∫ z' : Phase, kernelComposition μ P Q z z' ∂μ
        = ∫ z' : Phase, (∫ w : Phase, P z w * Q w z' ∂μ) ∂μ := rfl
      _ = ∫ w : Phase, (∫ z' : Phase, P z w * Q w z' ∂μ) ∂μ := hswap
      _ = ∫ w : Phase, P z w * (∫ z' : Phase, Q w z' ∂μ) ∂μ := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall fun w => ?_
            dsimp only
            rw [integral_const_mul]
      _ = ∫ w : Phase, P z w * 0 ∂μ := by simp [hQ.1]
      _ = 0 := by simp
  · intro z'
    have hint : Integrable (Function.uncurry (fun z w : Phase => P z w * Q w z'))
        (μ.prod μ) := by
      refine Integrable.of_bound ?_ (CP * CQ) (Filter.Eventually.of_forall fun p => ?_)
      · have hm1 : Measurable (fun p : Phase × Phase => P p.1 p.2) := hPm
        have hm2 : Measurable (fun p : Phase × Phase => Q p.2 z') :=
          hQm.comp (measurable_snd.prodMk measurable_const)
        exact (hm1.mul hm2).aestronglyMeasurable
      · rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hPb p.1 p.2) (hQb p.2 z') (abs_nonneg _) hCP
    have hswap := integral_integral_swap hint
    calc ∫ z : Phase, kernelComposition μ P Q z z' ∂μ
        = ∫ z : Phase, (∫ w : Phase, P z w * Q w z' ∂μ) ∂μ := rfl
      _ = ∫ w : Phase, (∫ z : Phase, P z w * Q w z' ∂μ) ∂μ := hswap
      _ = ∫ w : Phase, (∫ z : Phase, P z w ∂μ) * Q w z' ∂μ := by
            apply integral_congr_ae
            refine Filter.Eventually.of_forall fun w => ?_
            dsimp only
            rw [integral_mul_const]
      _ = ∫ w : Phase, 0 * Q w z' ∂μ := by simp [hP.2]
      _ = 0 := by simp

/-- `P Q + Q^* P` is pointwise symmetric when `P` is. -/
lemma isPointwiseSymmetric_pairComposition {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hP : IsPointwiseSymmetricKernel P) :
    IsPointwiseSymmetricKernel
      (fun z z' => kernelComposition μ P Q z z' +
        kernelComposition μ (transposedKernel Q) P z z') := by
  intro z z'
  have hQtm : Measurable (Function.uncurry (transposedKernel Q)) := by
    have hfun : Function.uncurry (transposedKernel Q) =
        (Function.uncurry Q) ∘ Prod.swap := by funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  have hQtb : ∀ z z', |transposedKernel Q z z'| ≤ CQ := fun z z' => hQb z' z
  have i1 : Integrable (fun w : Phase => P z w * Q w z') μ :=
    integrable_mul_section (μ := μ) hPm hQm hCP hCQ hPb hQb z z'
  have i2 : Integrable (fun w : Phase => transposedKernel Q z w * P w z') μ :=
    integrable_mul_section (μ := μ) hQtm hPm hCQ hCP hQtb hPb z z'
  have i1' : Integrable (fun w : Phase => P z' w * Q w z) μ :=
    integrable_mul_section (μ := μ) hPm hQm hCP hCQ hPb hQb z' z
  have i2' : Integrable (fun w : Phase => transposedKernel Q z' w * P w z) μ :=
    integrable_mul_section (μ := μ) hQtm hPm hCQ hCP hQtb hPb z' z
  unfold kernelComposition
  dsimp only
  rw [← integral_add i1 i2, ← integral_add i1' i2']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  simp only [transposedKernel]
  rw [hP z w, hP z' w]
  ring

end KernelAlgebra


section TruncatedQuadraticAverage

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma phi_backward_measurableEmbedding (D : ExactCoulombSetup σ T0 χ f)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    MeasurableEmbedding (D.Φ 0 s) := by
  have hrange : Set.range (D.Φ 0 s) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨D.Φ s 0 w, phi_backward_phi_forward D hs w⟩
  exact MeasurableEmbedding.of_measurable_inverse (phi_backward_measurable D hs)
    (by rw [hrange]; exact MeasurableSet.univ)
    (phi_forward_measurable D hs) (phi_forward_phi_backward D hs)

/-- Transporting separate centring from `μ₀` to `μ_s` along `Φ_{0,s}`. -/
lemma isSeparatelyCentred_pullback_backward (D : ExactCoulombSetup σ T0 χ f)
    {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {Q : Phase → Phase → ℝ}
    (hQm : Measurable (Function.uncurry Q))
    {CQ : ℝ} (hCQ : 0 ≤ CQ) (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hQ : IsSeparatelyCentredKernel (vlasovMeasure f 0) Q) :
    IsSeparatelyCentredKernel (vlasovMeasure f s)
      (fun z z' => Q (D.Φ 0 s z) (D.Φ 0 s z')) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hmap := D.frame.pushes_measure_backward s hs
  have emb := phi_backward_measurableEmbedding D hs
  have hψm := phi_backward_measurable D hs
  constructor
  · intro z
    have hint : Integrable (fun z' : Phase => Q (D.Φ 0 s z) (D.Φ 0 s z'))
        (vlasovMeasure f s) := by
      refine integrable_of_bounded_measurable_prob ?_ hCQ (fun z' => hQb _ _)
      exact hQm.comp ((measurable_const).prodMk (hψm.comp measurable_id))
    have hcomp := hmap.integral_comp emb (fun y : Phase => Q (D.Φ 0 s z) y)
    rw [hcomp]
    exact hQ.1 (D.Φ 0 s z)
  · intro z'
    have hint : Integrable (fun z : Phase => Q (D.Φ 0 s z) (D.Φ 0 s z'))
        (vlasovMeasure f s) := by
      refine integrable_of_bounded_measurable_prob ?_ hCQ (fun z => hQb _ _)
      exact hQm.comp ((hψm.comp measurable_id).prodMk (measurable_const))
    have hcomp := hmap.integral_comp emb (fun y : Phase => Q y (D.Φ 0 s z'))
    rw [hcomp]
    exact hQ.2 (D.Φ 0 s z')

/-- The frozen projection kernel is pointwise symmetric. -/
lemma isPointwiseSymmetric_exactCoulombProjectionKernel
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    IsPointwiseSymmetricKernel (exactCoulombProjectionKernel D N s t) := by
  have hT0 : 0 < T0 := D.base.hT0
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQam : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ ha_pos hs
  have hQdm : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ hd_pos hs
  have hQm : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [uncurry_truncatedDifferenceKernel_eq]
    exact hQam.sub hQdm
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hPb : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hs t ht z z'
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ hT0 hχ ha_pos
  obtain ⟨Bd, hBd0, hBd⟩ := m14_regPulled_bound hf hΦ hT0 hχ hd_pos
  set CQ : ℝ := Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
    Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)) with hCQdef
  have hCQ0 : 0 ≤ CQ := by
    have h1 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (exactTruncationScale_nonneg N) _
    have h2 : 0 ≤ softCutoffScale σ N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
    positivity
  have hQb : ∀ z z', |truncatedDifferenceKernel D N s z z'| ≤ CQ := by
    intro z z'
    unfold truncatedDifferenceKernel
    calc |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'|
        ≤ |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'| +
          |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'| :=
          abs_sub _ _
      _ ≤ CQ := by
          rw [hCQdef]
          exact add_le_add (hBa s hs z z') (hBd s hs z z')
  have hsym := isPointwiseSymmetric_pairComposition (μ := vlasovMeasure f 0)
    hPm hQm (div_nonneg hCP0 hd_pos.le) hCQ0 hPb hQb
    (D.ops.Pkernel_symmetric N s hs t ht)
  have hfun : (fun z z' => kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (truncatedDifferenceKernel D N s) z z' +
      kernelComposition (vlasovMeasure f 0)
        (transposedKernel (truncatedDifferenceKernel D N s))
        (D.ops.Pkernel N s t) z z') = exactCoulombProjectionKernel D N s t := by
    funext z z'
    unfold exactCoulombProjectionKernel truncatedDifferenceKernel
    rfl
  rwa [hfun] at hsym

/-- The frozen projection kernel is separately centred with respect to `μ₀`. -/
lemma isSeparatelyCentred_exactCoulombProjectionKernel
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0)
      (exactCoulombProjectionKernel D N s t) := by
  have hT0 : 0 < T0 := D.base.hT0
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQam : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ ha_pos hs
  have hQdm : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ hd_pos hs
  have hQm : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [uncurry_truncatedDifferenceKernel_eq]
    exact hQam.sub hQdm
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hPb : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hs t ht z z'
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ hT0 hχ ha_pos
  obtain ⟨Bd, hBd0, hBd⟩ := m14_regPulled_bound hf hΦ hT0 hχ hd_pos
  set CQ : ℝ := Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
    Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)) with hCQdef
  have hCQ0 : 0 ≤ CQ := by
    have h1 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (exactTruncationScale_nonneg N) _
    have h2 : 0 ≤ softCutoffScale σ N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
    positivity
  have hQb : ∀ z z', |truncatedDifferenceKernel D N s z z'| ≤ CQ := by
    intro z z'
    unfold truncatedDifferenceKernel
    calc |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'|
        ≤ |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'| +
          |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'| :=
          abs_sub _ _
      _ ≤ CQ := by
          rw [hCQdef]
          exact add_le_add (hBa s hs z z') (hBd s hs z z')
  -- separate centring of each regularised pulled-back kernel
  have hQa_cent : IsSeparatelyCentredKernel (vlasovMeasure f 0)
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s) :=
    ecm1_family_centred hf hΦ hT0 hχ ha_pos hs
  have hQd_cent : IsSeparatelyCentredKernel (vlasovMeasure f 0)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s) :=
    ecm1_family_centred hf hΦ hT0 hχ hd_pos hs
  have hQ_cent : IsSeparatelyCentredKernel (vlasovMeasure f 0)
      (truncatedDifferenceKernel D N s) := by
    have hcent := isSeparatelyCentred_sub_kernel (μ := vlasovMeasure f 0)
      hQam hQdm (by positivity : 0 ≤ Ba * (exactTruncationScale N ^ (-2 : ℝ) +
        exactTruncationScale N ^ (-2 : ℝ)))
      (by positivity : 0 ≤ Bd * (softCutoffScale σ N ^ (-2 : ℝ) +
        softCutoffScale σ N ^ (-2 : ℝ)))
      (fun z z' => hBa s hs z z') (fun z z' => hBd s hs z z') hQa_cent hQd_cent
    have hfun : (fun z z' => regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z') =
        truncatedDifferenceKernel D N s := by
      funext z z'; rfl
    rwa [hfun] at hcent
  have hP_cent : IsSeparatelyCentredKernel (vlasovMeasure f 0)
      (D.ops.Pkernel N s t) := D.ops.Pkernel_centred N s hs t ht
  have hQtm : Measurable (Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s))) := by
    have hfun : Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s)) =
        (Function.uncurry (truncatedDifferenceKernel D N s)) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  have hQtb : ∀ z z', |transposedKernel (truncatedDifferenceKernel D N s) z z'| ≤ CQ :=
    fun z z' => hQb z' z
  have hQt_cent : IsSeparatelyCentredKernel (vlasovMeasure f 0)
      (transposedKernel (truncatedDifferenceKernel D N s)) :=
    isSeparatelyCentred_transposedKernel hQ_cent
  have hCP' : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hd_pos.le
  have hPQ_cent := isSeparatelyCentred_kernelComposition (μ := vlasovMeasure f 0)
    hPm hQm hCP' hCQ0 hPb hQb hP_cent hQ_cent
  have hQtP_cent := isSeparatelyCentred_kernelComposition (μ := vlasovMeasure f 0)
    hQtm hPm hCQ0 hCP' hQtb hPb hQt_cent hP_cent
  have hPQm : Measurable (Function.uncurry
      (kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (truncatedDifferenceKernel D N s))) :=
    measurable_kernelComposition (μ := vlasovMeasure f 0) hPm hQm
  have hQtPm : Measurable (Function.uncurry
      (kernelComposition (vlasovMeasure f 0)
        (transposedKernel (truncatedDifferenceKernel D N s))
        (D.ops.Pkernel N s t))) :=
    measurable_kernelComposition (μ := vlasovMeasure f 0) hQtm hPm
  have hPQb : ∀ z z', |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
      (truncatedDifferenceKernel D N s) z z'| ≤ CP / softCutoffScale σ N * CQ :=
    fun z z' => abs_kernelComposition_le (μ := vlasovMeasure f 0)
      hPm hQm hCP' hCQ0 hPb hQb z z'
  have hQtPb : ∀ z z', |kernelComposition (vlasovMeasure f 0)
      (transposedKernel (truncatedDifferenceKernel D N s))
      (D.ops.Pkernel N s t) z z'| ≤ CQ * (CP / softCutoffScale σ N) :=
    fun z z' => abs_kernelComposition_le (μ := vlasovMeasure f 0)
      hQtm hPm hCQ0 hCP' hQtb hPb z z'
  have hsum_cent := isSeparatelyCentred_add_kernel (μ := vlasovMeasure f 0)
    hPQm hQtPm (by positivity : 0 ≤ CP / softCutoffScale σ N * CQ)
    (by positivity : 0 ≤ CQ * (CP / softCutoffScale σ N))
    hPQb hQtPb hPQ_cent hQtP_cent
  have hfun : (fun z z' => kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (truncatedDifferenceKernel D N s) z z' +
      kernelComposition (vlasovMeasure f 0)
        (transposedKernel (truncatedDifferenceKernel D N s))
        (D.ops.Pkernel N s t) z z') = exactCoulombProjectionKernel D N s t := by
    funext z z'
    unfold exactCoulombProjectionKernel truncatedDifferenceKernel
    rfl
  rwa [hfun] at hsum_cent

end TruncatedQuadraticAverage


section AvgBoundAssembly

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma isPointwiseSymmetric_pullback_quadratic (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hsT0 : s ∈ softTimeInterval T0)
    (htT0 : t ∈ softTimeInterval T0) :
    IsPointwiseSymmetricKernel
      (exactCoulombBackwardTruncatedQuadraticKernel D N s t) := by
  intro z z'
  rw [exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D le_rfl hN
      ⟨hsT0.1, hsT0.2⟩ ⟨htT0.1, htT0.2⟩ z z',
    exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D le_rfl hN
      ⟨hsT0.1, hsT0.2⟩ ⟨htT0.1, htT0.2⟩ z' z]
  exact isPointwiseSymmetric_exactCoulombProjectionKernel D hN hsT0 htT0 _ _

lemma isSeparatelyCentred_pullback_quadratic (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hsT0 : s ∈ softTimeInterval T0)
    (htT0 : t ∈ softTimeInterval T0) :
    IsSeparatelyCentredKernel (vlasovMeasure f s)
      (exactCoulombBackwardTruncatedQuadraticKernel D N s t) := by
  have hfix_m := measurable_exactCoulombProjectionKernel D hN hsT0 htT0
  obtain ⟨C, hC0, hCb⟩ := bounded_exactCoulombProjectionKernel D hN hsT0 htT0
  have hfix_c := isSeparatelyCentred_exactCoulombProjectionKernel D hN hsT0 htT0
  have hpull := isSeparatelyCentred_pullback_backward D hsT0 hfix_m hC0 hCb hfix_c
  have hfun : (fun z z' => exactCoulombProjectionKernel D N s t (D.Φ 0 s z) (D.Φ 0 s z')) =
      exactCoulombBackwardTruncatedQuadraticKernel D N s t := by
    funext z z'
    exact (exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D le_rfl hN
      ⟨hsT0.1, hsT0.2⟩ ⟨htT0.1, htT0.2⟩ z z').symm
  rwa [hfun] at hpull

/-- For a probability measure, the `L¹` norm is at most the `L²` norm. -/
lemma lintegral_abs_le_sqrt_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : AEMeasurable g μ) :
    (∫⁻ x, ENNReal.ofReal |g x| ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  have hgabs : AEMeasurable (fun x => |g x|) μ :=
    continuous_abs.measurable.comp_aemeasurable hg
  have hCS := lintegral_mul_le_sqrt (μ := μ) (f := fun x => |g x|) (g := fun _ => (1 : ℝ))
    (fun x => abs_nonneg _) (fun _ => by norm_num) hgabs aemeasurable_const
  have h1 : (fun x => ENNReal.ofReal (|g x| * 1)) = fun x => ENNReal.ofReal |g x| := by
    funext x; rw [mul_one]
  have h2 : (fun x => ENNReal.ofReal (|g x| ^ 2)) = fun x => ENNReal.ofReal ((g x) ^ 2) := by
    funext x; rw [sq_abs]
  have h3 : (∫⁻ x, ENNReal.ofReal ((1 : ℝ) ^ 2) ∂μ) = 1 := by
    have hfun : (fun _ : X => ENNReal.ofReal ((1 : ℝ) ^ 2)) = fun _ => (1 : ℝ≥0∞) := by
      funext x; norm_num
    rw [hfun, lintegral_const, measure_univ]
    simp
  rw [h1, h2, h3] at hCS
  have hone : (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 1 := by simp
  rw [hone, mul_one] at hCS
  exact hCS

/-- **`L¹(G_s)` bound for the truncated quadratic pair average** (the predicate
`ExactCoulombTruncatedQuadraticAvgBound` of m1's reduction, in explicit form).
It follows from the projection bound through the pullback identity, separate
centring and `secondMoment_pairKernelAverage`. -/
theorem exactCoulomb_truncatedQuadraticAvgBound_proof
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∫⁻ Z : Config N,
            ENNReal.ofReal
              |pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z|
            ∂(productLaw f s N)) ≤
          ENNReal.ofReal (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) := by
  obtain ⟨C, hC0, hCb⟩ := kernelHSSq_truncatedQuadratic_le D hTpos hT
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hCb, eventually_ge_atTop 2] with N hN hN2
  intro s hs t ht
  have hN1 : 1 ≤ N := by omega
  have hT0 : 0 < T0 := D.base.hT0
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht.1, ht.2.trans hT⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hsT0
  haveI : IsProbabilityMeasure (productLaw f s N) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure f s)
    infer_instance
  set Q : Phase → Phase → ℝ :=
    exactCoulombBackwardTruncatedQuadraticKernel D N s t with hQdef
  have hQm : Measurable (Function.uncurry Q) :=
    measurable_exactCoulombBackwardTruncatedQuadraticKernel D hN1 hsT0 htT0
  obtain ⟨CQ, hCQ0, hCQb⟩ :=
    bounded_exactCoulombBackwardTruncatedQuadraticKernel D hN1 hsT0 htT0
  have hsym : IsPointwiseSymmetricKernel Q :=
    isPointwiseSymmetric_pullback_quadratic D hN1 hsT0 htT0
  have hcentK : IsSeparatelyCentredKernel (vlasovMeasure f s) Q :=
    isSeparatelyCentred_pullback_quadratic D hN1 hsT0 htT0
  have hcent : IsSeparatelyCentred (vlasovMeasure f s) Q := hcentK
  have h2 := pairKernelAverage_sq_integral_le_kernelHSSq (N := N) hN1
    (μ := vlasovMeasure f s) (P := Q) hQm ⟨CQ, hCQ0, hCQb⟩ hsym hcent
  have h2' : ∫ Z : Config N, (pairKernelAverage Q Z) ^ 2 ∂(productLaw f s N) ≤
      kernelHSSq (vlasovMeasure f s) Q := by
    simpa [productLaw, productMeasure, vlasovMeasure, oneParticleMeasure] using h2
  have hHS0 : 0 ≤ kernelHSSq (vlasovMeasure f s) Q := by
    unfold kernelHSSq
    exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _
  have hsq : kernelHSSq (vlasovMeasure f s) Q ≤
      (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 2 := by
    have hHS := hN s hs t ht
    have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hHS 2
    rwa [Real.sq_sqrt hHS0] at hsq'
  have hbddB : ∃ CB : ℝ, 0 ≤ CB ∧
      ∀ Z : Config N, |pairKernelAverage Q Z| ≤ CB := by
    refine ⟨(N : ℝ) * CQ, mul_nonneg (Nat.cast_nonneg N) hCQ0, ?_⟩
    intro Z
    have := pairKernelAverage_abs_le (N := N) (P := Q) hCQb Z
    linarith
  obtain ⟨CB, hCB0, hCBb⟩ := hbddB
  have hBm : Measurable (fun Z : Config N => pairKernelAverage Q Z) :=
    measurable_pairKernelAverage hQm
  have hint_sq : Integrable (fun Z : Config N => (pairKernelAverage Q Z) ^ 2)
      (productLaw f s N) := by
    refine Integrable.of_bound (hBm.pow_const 2).aestronglyMeasurable (CB ^ 2) ?_
    refine Filter.Eventually.of_forall fun Z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (pairKernelAverage Q Z) ^ 2 = |pairKernelAverage Q Z| ^ 2 := (sq_abs _).symm
      _ ≤ CB ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hCBb Z) 2
  have hlin : (∫⁻ Z : Config N, ENNReal.ofReal ((pairKernelAverage Q Z) ^ 2)
        ∂(productLaw f s N)) =
      ENNReal.ofReal (∫ Z : Config N, (pairKernelAverage Q Z) ^ 2 ∂(productLaw f s N)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_sq
      (Filter.Eventually.of_forall fun Z => sq_nonneg _)).symm
  have hlint_sq : (∫⁻ Z : Config N,
        ENNReal.ofReal ((pairKernelAverage Q Z) ^ 2) ∂(productLaw f s N)) ≤
      ENNReal.ofReal ((C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 2) := by
    rw [hlin]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans h2' hsq
  have hB_meas : AEMeasurable (fun Z : Config N => pairKernelAverage Q Z)
      (productLaw f s N) := hBm.aemeasurable
  have hL1 := lintegral_abs_le_sqrt_sq hB_meas
  have hsqrt_le : (∫⁻ Z : Config N,
        ENNReal.ofReal ((pairKernelAverage Q Z) ^ 2) ∂(productLaw f s N)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) := by
    have hX0 : 0 ≤ C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
      have hd : 0 ≤ softCutoffScale σ N := softCutoffScale_nonneg σ N
      have hl : 0 ≤ Real.sqrt (softLogScale σ N) := Real.sqrt_nonneg _
      positivity
    calc (∫⁻ Z : Config N,
          ENNReal.ofReal ((pairKernelAverage Q Z) ^ 2) ∂(productLaw f s N)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) ^ 2)) ^
            (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hlint_sq (by norm_num)
      _ = ENNReal.ofReal (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hX0 2) (by norm_num)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
          norm_num
  exact hL1.trans hsqrt_le

end AvgBoundAssembly

end RieszChaos.ProofsB
