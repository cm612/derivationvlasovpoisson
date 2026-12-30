module

public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupProjection
public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupFrame
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.HSkernel
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinalCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

set_option maxHeartbeats 790000 in
/-- Integrability of a bounded-row times a column-`L¹` kernel slice. -/
lemma integrable_bdd_mul_col_slice {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (fun p : Phase × Phase => P p.1 p.2))
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2))
    {CP : ℝ} (hCP0 : 0 ≤ CP) (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQcol_int : ∀ z' : Phase, Integrable (fun w : Phase => |Q w z'|) μ)
    (z z' : Phase) :
    Integrable (fun w : Phase => P z w * Q w z') μ := by
  have hPsec : Measurable (fun w : Phase => P z w) := measurable_slice_right hPm z
  have hQsec : Measurable (fun w : Phase => Q w z') := measurable_slice_left hQm z'
  have hm : AEStronglyMeasurable (fun w : Phase => P z w * Q w z') μ :=
    (hPsec.mul hQsec).aestronglyMeasurable
  refine Integrable.mono' ((hQcol_int z').const_mul CP) hm
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hPb z w) (abs_nonneg _)

set_option maxHeartbeats 790000 in
/-- Difference of the fixed-frame discarded quadratic kernels at `t'` and `t`
is the Schur-kernel projection of the canonical increment. -/
lemma discardedQuadraticKernelFrame_sub {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    discardedQuadraticKernelFrame D N s t' z z' -
        discardedQuadraticKernelFrame D N s t z z' =
      kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
          (discardedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (discardedDifferenceKernel D N s))
          (qKernelD D N s t t') z z' := by
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega : 0 < N)
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hCPd0 : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hdpos.le
  let P1 : Phase → Phase → ℝ := D.ops.Pkernel N s t'
  let P2 : Phase → Phase → ℝ := D.ops.Pkernel N s t
  let Q : Phase → Phase → ℝ := discardedDifferenceKernel D N s
  have hP1m : Measurable (fun p : Phase × Phase => P1 p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
  have hP2m : Measurable (fun p : Phase × Phase => P2 p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    change Measurable (Function.uncurry Q)
    exact measurable_discardedDifferenceKernel D N hs
  have hP1b : ∀ a b, |P1 a b| ≤ CP / softCutoffScale σ N :=
    fun a b => hCP N hN s hs t' ht' a b
  have hP2b : ∀ a b, |P2 a b| ≤ CP / softCutoffScale σ N :=
    fun a b => hCP N hN s hs t ht a b
  obtain ⟨Cdisc, hCdisc0, hcol, hrow⟩ := discardedDifferenceKernel_l1_bounds D hN hs
  have hQcol_int : ∀ b : Phase, Integrable (fun w : Phase => |Q w b|) (vlasovMeasure f 0) := by
    intro b
    have hq := measurable_slice_left hQm b
    exact (integrable_of_lintegral_ofReal_le hq hCdisc0 (hcol b)).abs
  have hP1Qz : ∀ a b : Phase, Integrable (fun w : Phase => P1 a w * Q w b) (vlasovMeasure f 0) :=
    fun a b => integrable_bdd_mul_col_slice hP1m hQm hCPd0 hP1b hQcol_int a b
  have hP2Qz : ∀ a b : Phase, Integrable (fun w : Phase => P2 a w * Q w b) (vlasovMeasure f 0) :=
    fun a b => integrable_bdd_mul_col_slice hP2m hQm hCPd0 hP2b hQcol_int a b
  have hQP1 : ∀ a b : Phase, Integrable (fun w : Phase => Q w a * P1 w b) (vlasovMeasure f 0) := by
    intro a b
    have hPsec : Measurable (fun w : Phase => P1 w b) := measurable_slice_left hP1m b
    have hQsec : Measurable (fun w : Phase => Q w a) := measurable_slice_left hQm a
    have hm : AEStronglyMeasurable (fun w : Phase => Q w a * P1 w b) (vlasovMeasure f 0) :=
      (hQsec.mul hPsec).aestronglyMeasurable
    refine Integrable.mono' ((hQcol_int a).const_mul (CP / softCutoffScale σ N)) hm
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Q w a| * |P1 w b| ≤ |Q w a| * (CP / softCutoffScale σ N) :=
          mul_le_mul_of_nonneg_left (hP1b w b) (abs_nonneg _)
      _ = (CP / softCutoffScale σ N) * |Q w a| := by ring
  have hQP2 : ∀ a b : Phase, Integrable (fun w : Phase => Q w a * P2 w b) (vlasovMeasure f 0) := by
    intro a b
    have hPsec : Measurable (fun w : Phase => P2 w b) := measurable_slice_left hP2m b
    have hQsec : Measurable (fun w : Phase => Q w a) := measurable_slice_left hQm a
    have hm : AEStronglyMeasurable (fun w : Phase => Q w a * P2 w b) (vlasovMeasure f 0) :=
      (hQsec.mul hPsec).aestronglyMeasurable
    refine Integrable.mono' ((hQcol_int a).const_mul (CP / softCutoffScale σ N)) hm
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Q w a| * |P2 w b| ≤ |Q w a| * (CP / softCutoffScale σ N) :=
          mul_le_mul_of_nonneg_left (hP2b w b) (abs_nonneg _)
      _ = (CP / softCutoffScale σ N) * |Q w a| := by ring
  have hpart1 : kernelComposition (vlasovMeasure f 0) P1 Q z z' -
      kernelComposition (vlasovMeasure f 0) P2 Q z z' =
      kernelComposition (vlasovMeasure f 0) (fun a b => P1 a b - P2 a b) Q z z' := by
    unfold kernelComposition
    rw [← integral_sub (hP1Qz z z') (hP2Qz z z')]
    apply integral_congr_ae
    filter_upwards with w
    ring
  have hpart2 : kernelComposition (vlasovMeasure f 0) (transposedKernel Q) P1 z z' -
      kernelComposition (vlasovMeasure f 0) (transposedKernel Q) P2 z z' =
      kernelComposition (vlasovMeasure f 0) (transposedKernel Q)
        (fun a b => P1 a b - P2 a b) z z' := by
    unfold kernelComposition transposedKernel
    rw [← integral_sub (hQP1 z z') (hQP2 z z')]
    apply integral_congr_ae
    filter_upwards with w
    ring
  have hsub_eq : (fun a b : Phase => P1 a b - P2 a b) = qKernelD D N s t t' := by
    funext a b
    dsimp only [P1, P2]
    unfold qKernelD
    rfl
  have h1 : discardedQuadraticKernelFrame D N s t' z z' =
      kernelComposition (vlasovMeasure f 0) P1 Q z z' +
        kernelComposition (vlasovMeasure f 0) (transposedKernel Q) P1 z z' := rfl
  have h2 : discardedQuadraticKernelFrame D N s t z z' =
      kernelComposition (vlasovMeasure f 0) P2 Q z z' +
        kernelComposition (vlasovMeasure f 0) (transposedKernel Q) P2 z z' := rfl
  rw [h1, h2]
  calc (kernelComposition (vlasovMeasure f 0) P1 Q z z' +
          kernelComposition (vlasovMeasure f 0) (transposedKernel Q) P1 z z') -
        (kernelComposition (vlasovMeasure f 0) P2 Q z z' +
          kernelComposition (vlasovMeasure f 0) (transposedKernel Q) P2 z z')
      = (kernelComposition (vlasovMeasure f 0) P1 Q z z' -
          kernelComposition (vlasovMeasure f 0) P2 Q z z') +
        (kernelComposition (vlasovMeasure f 0) (transposedKernel Q) P1 z z' -
          kernelComposition (vlasovMeasure f 0) (transposedKernel Q) P2 z z') := by ring
    _ = kernelComposition (vlasovMeasure f 0) (fun a b => P1 a b - P2 a b) Q z z' +
        kernelComposition (vlasovMeasure f 0) (transposedKernel Q)
          (fun a b => P1 a b - P2 a b) z z' := by rw [hpart1, hpart2]
    _ = kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t') Q z z' +
        kernelComposition (vlasovMeasure f 0) (transposedKernel Q)
          (qKernelD D N s t t') z z' := by rw [hsub_eq]

set_option maxHeartbeats 790000 in
/-- Pointwise symmetry of the physical discarded quadratic kernel. -/
lemma discardedQuadraticKernel_symmetric {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    IsPointwiseSymmetricKernel (exactCoulombBackwardDiscardedQuadraticKernel D N s t) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs
  intro z z'
  have hPsym : IsPointwiseSymmetricKernel
      (fun z w => D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)) :=
    fun z w => D.ops.Pkernel_symmetric N s hs t ht (D.Φ 0 s z) (D.Φ 0 s w)
  let Q : Phase → Phase → ℝ := exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s
  have h := quadraticKernel_symmetric (μ := vlasovMeasure f s)
    (P := fun z w => D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)) (Q := Q) hPsym z z'
  simpa [exactCoulombBackwardDiscardedQuadraticKernel,
    exactCoulombBackwardQuadraticKernelOf, Q] using h

set_option maxHeartbeats 790000 in
/-- Separate centring of the physical discarded quadratic kernel. -/
lemma discardedQuadraticKernel_separatelyCentred {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) :
    IsSeparatelyCentredKernel (vlasovMeasure f s)
      (exactCoulombBackwardDiscardedQuadraticKernel D N s t) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs
  have hNpos : 0 < N := by omega
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := D.base.limiting.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound D.base.limiting
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one D.base.limiting D.base.hT0 D.frame hs
  let P : Phase → Phase → ℝ := fun z w =>
    D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)
  let Q : Phase → Phase → ℝ := exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s
  have hPmU : Measurable (Function.uncurry P) := by
    have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
      (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
    have hΦm : Measurable (fun z : Phase => D.Φ 0 s z) :=
      (D.frame.pushes_measure_backward s hs).measurable
    have hmap : Measurable (fun p : Phase × Phase =>
        (D.Φ 0 s p.1, D.Φ 0 s p.2)) :=
      (hΦm.comp measurable_fst).prodMk (hΦm.comp measurable_snd)
    exact hPpair.comp hmap
  have hQmU : Measurable (Function.uncurry Q) :=
    measurable_exactCoulombBackwardQDiscarded D N hs
  have hPm : Measurable (fun p : Phase × Phase => P p.1 p.2) := by
    change Measurable (Function.uncurry P); exact hPmU
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    change Measurable (Function.uncurry Q); exact hQmU
  have hCPd0 : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hdpos.le
  have hPb : ∀ z w, |P z w| ≤ CP / softCutoffScale σ N := by
    intro z w
    have h := hCP N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s w)
    simpa [P, div_eq_mul_inv] using h
  have hPsym : IsPointwiseSymmetricKernel P := by
    intro z w
    exact D.ops.Pkernel_symmetric N s hs t ht (D.Φ 0 s z) (D.Φ 0 s w)
  have hPken_m : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hPken_b : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hs t ht z z'
  have hPcen : IsSeparatelyCentredKernel (vlasovMeasure f s) P :=
    isSeparatelyCentred_pullback_backward (D := D) hs hPken_m hCPd0 hPken_b
      (D.ops.Pkernel_centred N s hs t ht)
  have hQcen : IsSeparatelyCentredKernel (vlasovMeasure f s) Q :=
    exactCoulomb_Qdisc_separatelyCentred D hN hs
  let CQ : ℝ := 2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))
  have hCQ0 : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (by norm_num)
      (mul_nonneg hBψ0 (mul_nonneg hCρ0 (tailBallR_nonneg _)))
  have hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) (vlasovMeasure f s) ∧
        (∫ w : Phase, |Q w v| ∂(vlasovMeasure f s)) ≤ CQ := by
    intro v
    have h := exactCoulomb_Qdisc_col_integrable_and_bound D hN hs hCρ0 hρs
      hBψ0 hψs hρint v
    exact ⟨h.1.abs, by simpa [CQ, Q] using h.2⟩
  have hmain := quadraticKernel_separatelyCentred (μ := vlasovMeasure f s)
    hPmU hQmU hCPd0 hCQ0 hPb hPsym hPcen hQcen hQcol
  unfold exactCoulombBackwardDiscardedQuadraticKernel exactCoulombBackwardQuadraticKernelOf
  simpa only [P, Q] using hmain

set_option maxHeartbeats 790000 in
/-- Measurability in the phase pair of the physical discarded quadratic kernel. -/
lemma measurable_exactCoulombBackwardDiscardedQuadraticKernel
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry
      (exactCoulombBackwardDiscardedQuadraticKernel D N s t)) := by
  have hF := measurable_discardedQuadraticKernelFrame D hN hs ht
  have hFp : Measurable (fun p : Phase × Phase =>
      discardedQuadraticKernelFrame D N s t p.1 p.2) := by
    change Measurable (Function.uncurry (discardedQuadraticKernelFrame D N s t))
    exact hF
  have hΦm : Measurable (fun z : Phase => D.Φ 0 s z) :=
    (D.frame.pushes_measure_backward s hs).measurable
  have hmap : Measurable (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) :=
    (hΦm.comp measurable_fst).prodMk (hΦm.comp measurable_snd)
  have hpull : (fun p : Phase × Phase =>
      exactCoulombBackwardDiscardedQuadraticKernel D N s t p.1 p.2) =
      fun p : Phase × Phase =>
        discardedQuadraticKernelFrame D N s t (D.Φ 0 s p.1) (D.Φ 0 s p.2) := by
    funext p
    exact exactCoulombBackwardDiscardedQuadraticKernel_eq_pullback D le_rfl hN
      ⟨hs.1, hs.2⟩ ⟨ht.1, ht.2⟩ p.1 p.2
  change Measurable (fun p : Phase × Phase =>
    exactCoulombBackwardDiscardedQuadraticKernel D N s t p.1 p.2)
  rw [hpull]
  exact hFp.comp hmap

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

set_option maxHeartbeats 790000 in
/-- Hilbert–Schmidt bound for the increment of the fixed-frame discarded
quadratic kernel. -/
lemma kernelHSSq_discardedQuadraticFrame_diff_le
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {Mrow C_a : ℝ}
    (hMrow0 : 0 ≤ Mrow) (hCa0 : 0 ≤ C_a)
    (hrow : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow)
    (hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |discardedDifferenceKernel D N s w z'|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal C_a)
    (hQrow : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |discardedDifferenceKernel D N s z w|
        ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal C_a) :
    kernelHSSq (vlasovMeasure f 0)
        (fun z z' => discardedQuadraticKernelFrame D N s t' z z' -
          discardedQuadraticKernelFrame D N s t z z') ≤
      (2 * Mrow * C_a) ^ 2 := by
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hNpos : 0 < N := by omega
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  let CPd : ℝ := 2 * CP / softCutoffScale σ N
  have hCPd0 : 0 ≤ CPd := by
    dsimp [CPd]
    exact div_nonneg (mul_nonneg (by norm_num) hCP0) hdpos.le
  have hPmQ : Measurable (fun p : Phase × Phase =>
      qKernelD D N s t t' p.1 p.2) := by
    have h1 : Measurable (fun p : Phase × Phase =>
        D.ops.Pkernel N s t' p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
    have h2 : Measurable (fun p : Phase × Phase =>
        D.ops.Pkernel N s t p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
    unfold qKernelD
    exact h1.sub h2
  have hQbP : ∀ z z', |qKernelD D N s t t' z z'| ≤ CPd := by
    intro z z'
    have h1 := hCP N hN s hs t' ht' z z'
    have h2 := hCP N hN s hs t ht z z'
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h1 h2
    unfold qKernelD
    have hCPd_eq : CPd = CP * (softCutoffScale σ N)⁻¹ +
        CP * (softCutoffScale σ N)⁻¹ := by
      dsimp [CPd]; rw [div_eq_mul_inv]; ring
    linarith [hsub, h1, h2, hCPd_eq]
  let Q : Phase → Phase → ℝ := discardedDifferenceKernel D N s
  have hQmU : Measurable (Function.uncurry Q) :=
    measurable_discardedDifferenceKernel D N hs
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    change Measurable (Function.uncurry Q); exact hQmU
  have hrow_ae : ∀ᵐ z : Phase ∂(vlasovMeasure f 0),
      (∫⁻ w : Phase, ‖Q z w‖ₑ ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal C_a := by
    filter_upwards with z
    have hEq : (fun w : Phase => ‖Q z w‖ₑ) =
        fun w : Phase => ENNReal.ofReal |Q z w| := by
      funext w; rw [Real.eNorm_eq_ofReal_abs]
    rw [hEq]
    exact hQrow z
  have hcol_ae : ∀ᵐ z' : Phase ∂(vlasovMeasure f 0),
      (∫⁻ w : Phase, ‖Q w z'‖ₑ ∂(vlasovMeasure f 0)) ≤ ENNReal.ofReal C_a := by
    filter_upwards with z'
    have hEq : (fun w : Phase => ‖Q w z'‖ₑ) =
        fun w : Phase => ENNReal.ofReal |Q w z'| := by
      funext w; rw [Real.eNorm_eq_ofReal_abs]
    rw [hEq]
    exact hQcol z'
  obtain ⟨TQ, hTQrep, hTQnorm⟩ :=
    exists_represents_of_lintegral_bounds hQmU hCa0 hCa0 hrow_ae hcol_ae
  have hTQnorm' : ‖TQ‖ ≤ C_a := by
    refine hTQnorm.trans_eq ?_
    rw [show C_a * C_a = C_a ^ 2 by ring, Real.sqrt_sq hCa0]
  obtain ⟨hHS, hHSnorm⟩ :=
    qKernelD_operator_hs_norm D hN hs ht ht' hMrow0 hrow
  have hTPrep : RepresentsIntegralOperator (qKernelD D N s t t')
      (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) :=
    qKernelD_represents_e4 D hN hs ht ht'
  have hproj := kernelHSSq_projection_le_of_schur
    (μ := vlasovMeasure f 0) (P := qKernelD D N s t t') (Q := Q)
    hPmQ hQm hCPd0 hCa0 hCa0 hQbP hQcol hQrow hTPrep hTQrep hHS
  have hnormprod : hsNorm (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS *
      ‖TQ‖ ≤ Mrow * C_a :=
    mul_le_mul hHSnorm hTQnorm' (norm_nonneg TQ) hMrow0
  have hbound : kernelHSSq (vlasovMeasure f 0)
      (fun z z' => kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
          (discardedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (discardedDifferenceKernel D N s))
          (qKernelD D N s t t') z z') ≤ (2 * Mrow * C_a) ^ 2 := by
    calc kernelHSSq (vlasovMeasure f 0) _
        ≤ (2 * hsNorm (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS * ‖TQ‖) ^ 2 :=
          hproj
      _ ≤ (2 * Mrow * C_a) ^ 2 := by
          have hbase0 : 0 ≤ 2 * hsNorm
              (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS * ‖TQ‖ :=
            mul_nonneg (mul_nonneg (by norm_num) (hsNorm_nonneg _ _)) (norm_nonneg _)
          have hle : 2 * hsNorm
              (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS * ‖TQ‖ ≤
              2 * Mrow * C_a := by
            nlinarith [hnormprod]
          exact pow_le_pow_left₀ hbase0 hle 2
  rw [show (fun z z' => discardedQuadraticKernelFrame D N s t' z z' -
        discardedQuadraticKernelFrame D N s t z z') =
      fun z z' => kernelComposition (vlasovMeasure f 0) (qKernelD D N s t t')
          (discardedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (discardedDifferenceKernel D N s))
          (qKernelD D N s t t') z z' from by
    funext z z'
    exact discardedQuadraticKernelFrame_sub D hN hs ht ht' z z']
  exact hbound

end RieszChaos.ProofsB
