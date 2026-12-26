module

public import RieszChaos.ProofsB.M2FourthPair.RowBoundsAux
public import RieszChaos.ProofsB.ECFullEnvelope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.M2PairFourth

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc RieszChaos.ProofsB.SoftGrad

lemma truncatedDifferenceKernel_eq_projectionDifferenceKernel
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s : ℝ) :
    truncatedDifferenceKernel D N s = projectionDifferenceKernel χ f D.Φ σ N s := by
  unfold truncatedDifferenceKernel projectionDifferenceKernel exactTruncationScale softTruncationScale
  rfl

/-- Linearity of the kernel composition in the left kernel at a fixed pair of
arguments. -/
lemma kernelComposition_sub_left {μ : Measure Phase}
    {P₁ P₂ Q : Phase → Phase → ℝ} {z z' : Phase}
    (h₁ : Integrable (fun w : Phase => P₁ z w * Q w z') μ)
    (h₂ : Integrable (fun w : Phase => P₂ z w * Q w z') μ) :
    kernelComposition μ P₁ Q z z' - kernelComposition μ P₂ Q z z' =
      kernelComposition μ (fun w w' => P₁ w w' - P₂ w w') Q z z' := by
  unfold kernelComposition
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards with w
  ring

/-- Linearity of the transposed kernel composition in its right (second) kernel
at a fixed pair of arguments. -/
lemma kernelComposition_transposed_sub_left {μ : Measure Phase}
    {Q P₁ P₂ : Phase → Phase → ℝ} {z z' : Phase}
    (h₁ : Integrable (fun w : Phase => Q w z * P₁ w z') μ)
    (h₂ : Integrable (fun w : Phase => Q w z * P₂ w z') μ) :
    kernelComposition μ (transposedKernel Q) P₁ z z' -
        kernelComposition μ (transposedKernel Q) P₂ z z' =
      kernelComposition μ (transposedKernel Q) (fun w w' => P₁ w w' - P₂ w w') z z' := by
  unfold kernelComposition transposedKernel
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards with w
  ring

/-- The fixed-frame increment of the truncated quadratic kernel is the frame
expression in `qKernelD` and `truncatedDifferenceKernel`. -/
lemma exactCoulombProjectionKernel_diff_eq_frame
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    (fun z z' : Phase => exactCoulombProjectionKernel D N s t' z z' -
        exactCoulombProjectionKernel D N s t z z') =
      fun z z' => kernelComposition (vlasovMeasure f 0)
          (qKernelD D N s t t') (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (qKernelD D N s t t') z z' := by
  have hT0 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hT00 : 0 < T0 := hT0
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hσ0 : 0 < σ := D.base.hσ0
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  have hPm1 : Measurable (Function.uncurry (D.ops.Pkernel N s t')) :=
    (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
  have hPm2 : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQm : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [truncatedDifferenceKernel_eq_projectionDifferenceKernel]
    exact m14_projectionDifferenceKernel_measurable hf hΦ hT0 hχ hσ0 (by omega : 1 < N) hs
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  let CPd : ℝ := CP / softCutoffScale σ N
  have hCPd0 : 0 ≤ CPd := div_nonneg hCP0 hd_pos.le
  have hPb1 : ∀ z z', |D.ops.Pkernel N s t' z z'| ≤ CPd := fun z z' =>
    hCP N hN1 s hs t' ht' z z'
  have hPb2 : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CPd := fun z z' =>
    hCP N hN1 s hs t ht z z'
  obtain ⟨CQ, hCQ0, hCQb0⟩ :=
    m14_projectionDifferenceKernel_bound hf hΦ hT0 hχ hσ0 (by omega : 1 < N)
  have hCQb : ∀ z z', |truncatedDifferenceKernel D N s z z'| ≤ CQ := by
    intro z z'
    rw [truncatedDifferenceKernel_eq_projectionDifferenceKernel]
    exact hCQb0 s hs z z'
  have hQtm : Measurable (Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s))) := by
    have hfun : Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s)) =
        (Function.uncurry (truncatedDifferenceKernel D N s)) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  funext z z'
  have hunf1 : exactCoulombProjectionKernel D N s t' z z' =
      kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t')
        (truncatedDifferenceKernel D N s) z z' +
      kernelComposition (vlasovMeasure f 0)
        (transposedKernel (truncatedDifferenceKernel D N s))
        (D.ops.Pkernel N s t') z z' := by
    unfold exactCoulombProjectionKernel
    rfl
  have hunf2 : exactCoulombProjectionKernel D N s t z z' =
      kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (truncatedDifferenceKernel D N s) z z' +
      kernelComposition (vlasovMeasure f 0)
        (transposedKernel (truncatedDifferenceKernel D N s))
        (D.ops.Pkernel N s t) z z' := by
    unfold exactCoulombProjectionKernel
    rfl
  have hPQ1' : Integrable (fun w : Phase =>
      D.ops.Pkernel N s t' z w * truncatedDifferenceKernel D N s w z') (vlasovMeasure f 0) :=
    integrable_mul_section hPm1 hQm hCPd0 hCQ0 hPb1 hCQb z z'
  have hPQ1 : Integrable (fun w : Phase =>
      D.ops.Pkernel N s t z w * truncatedDifferenceKernel D N s w z') (vlasovMeasure f 0) :=
    integrable_mul_section hPm2 hQm hCPd0 hCQ0 hPb2 hCQb z z'
  have hQP1' : Integrable (fun w : Phase =>
      truncatedDifferenceKernel D N s w z * D.ops.Pkernel N s t' w z') (vlasovMeasure f 0) := by
    exact integrable_mul_section hQtm hPm1 hCQ0 hCPd0
      (fun a b => by simpa [transposedKernel] using hCQb b a) hPb1 z z'
  have hQP1 : Integrable (fun w : Phase =>
      truncatedDifferenceKernel D N s w z * D.ops.Pkernel N s t w z') (vlasovMeasure f 0) := by
    exact integrable_mul_section hQtm hPm2 hCQ0 hCPd0
      (fun a b => by simpa [transposedKernel] using hCQb b a) hPb2 z z'
  have hsub1 := kernelComposition_sub_left (μ := vlasovMeasure f 0) hPQ1' hPQ1
  have hsub2 := kernelComposition_transposed_sub_left (μ := vlasovMeasure f 0) hQP1' hQP1
  rw [hunf1, hunf2]
  calc
    (kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t')
          (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (D.ops.Pkernel N s t') z z') -
      (kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (D.ops.Pkernel N s t) z z')
      = (kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t')
            (truncatedDifferenceKernel D N s) z z' -
          kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
            (truncatedDifferenceKernel D N s) z z') +
        (kernelComposition (vlasovMeasure f 0)
            (transposedKernel (truncatedDifferenceKernel D N s))
            (D.ops.Pkernel N s t') z z' -
          kernelComposition (vlasovMeasure f 0)
            (transposedKernel (truncatedDifferenceKernel D N s))
            (D.ops.Pkernel N s t) z z') := by ring
    _ = kernelComposition (vlasovMeasure f 0)
          (fun w w' => D.ops.Pkernel N s t' w w' - D.ops.Pkernel N s t w w')
          (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (fun w w' => D.ops.Pkernel N s t' w w' - D.ops.Pkernel N s t w w') z z' := by
        rw [hsub1, hsub2]
    _ = kernelComposition (vlasovMeasure f 0)
          (qKernelD D N s t t') (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (qKernelD D N s t t') z z' := rfl

end RieszChaos.ProofsB.M2PairFourth
