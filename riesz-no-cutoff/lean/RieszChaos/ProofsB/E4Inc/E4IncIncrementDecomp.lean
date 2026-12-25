module

public import RieszChaos.ProofsB.E4Inc.E4IncQuadraticSub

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

private lemma contDiff_phiForward_slice
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun z : Phase => D.Φ s 0 z) := by
  have h := D.frame.contDiffOn
  have hc : ContDiffOn ℝ 1 (fun z : Phase => D.Φ s 0 z) (Set.univ : Set Phase) :=
    ContDiffOn.comp (g := fun q : ℝ × Phase => D.Φ q.1 0 q.2)
      (f := fun z : Phase => ((s, z) : ℝ × Phase))
      (t := softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (s := (Set.univ : Set Phase)) h
      (contDiffOn_const.prodMk contDiffOn_id) (fun z _ => ⟨hs, mem_univ _⟩)
  exact contDiffOn_univ.mp hc

private lemma exactCoulombPhysicalKernel_contDiff_forward
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {t s : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) :=
  contDiff_physKernel_phase D hs ht

/-- Subtraction linearity of the ordered pair average. -/
lemma pairKernelAverage_sub_e4 {N : ℕ} (P₁ P₂ : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage P₁ Z - pairKernelAverage P₂ Z =
      pairKernelAverage (fun z z' => P₁ z z' - P₂ z z') Z := by
  unfold pairKernelAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hij]
  · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij, sub_zero]

private lemma meas_phiForward_slice
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Measurable (fun z : Phase => D.Φ s 0 z) :=
  (contDiff_phiForward_slice D hs).continuous.measurable

private lemma measurable_physKernel_uncurry_forward
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {t s : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z')) :=
  (exactCoulombPhysicalKernel_contDiff_forward D hs ht).continuous.measurable

/-- The physical increment decomposition.  The difference of the truncated
backward error at `t'` and `t` splits into the free-transport increment, the
truncated force increment, the pairing increment linear in
`Q = P_{s,t'} - P_{s,t}`, and the quadratic increment linear in `Q`; the
`b_s^d` pair average is independent of `t` and cancels. -/
theorem exactCoulombBackwardErrorTruncated_sub_decomp
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    (Z : Config N) :
    exactCoulombBackwardErrorTruncated D T N s t' Z -
        exactCoulombBackwardErrorTruncated D T N s t Z =
      exactCoulombFreeTransportTermIncrement D T N s t t' Z +
        (exactCoulombTruncatedForceTerm D N s t' Z -
          exactCoulombTruncatedForceTerm D N s t Z) +
        kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
          (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s) +
        pairKernelAverage
          (fun z z' =>
            kernelComposition (vlasovMeasure f s) (physIncrementKernel D N s t t')
                (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
              kernelComposition (vlasovMeasure f s)
                (transposedKernel
                  (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
                (physIncrementKernel D N s t t') z z') Z := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  let μ0 := vlasovMeasure f 0
  let Td : Phase → Phase → ℝ :=
    regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Md, hMd0, hMdb⟩ :=
    ecm1_regPulled_bound hf (ec_frameFields D) hT0 hχ ha
  have hP₁b : ∀ z z', |D.ops.Pkernel N s t' z z'| ≤ CP / softCutoffScale σ N := by
    intro z z'
    simpa [div_eq_mul_inv] using hCP N hN1 s hs0 t' ht'0 z z'
  have hP₂b : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N := by
    intro z z'
    simpa [div_eq_mul_inv] using hCP N hN1 s hs0 t ht0 z z'
  have hTdb : ∀ z z', |Td z z'| ≤ Md := by
    intro z z'
    exact hMdb s hs0 z z'
  have hP₁m : Measurable (Function.uncurry (D.ops.Pkernel N s t')) :=
    measurable_Pkernel_operator D.ops N hs0 ht'0
  have hP₂m : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    measurable_Pkernel_operator D.ops N hs0 ht0
  have hTdm : Measurable (Function.uncurry Td) := by
    have hK := measurable_regularisedLinearisedKernel_soft (χ := χ) hχ hf hs0 ha.le
    have hΦs := meas_phiForward_slice D hs0
    have hpair : Measurable (fun p : Phase × Phase =>
        (D.Φ s 0 p.1, D.Φ s 0 p.2)) :=
      (hΦs.comp measurable_fst).prodMk (hΦs.comp measurable_snd)
    have hcomp := hK.comp hpair
    unfold Td regularisedPulledBackKernel Function.uncurry
    exact hcomp
  have hpair_diff := kernelPairing_sub_left (μ := μ0)
    (P₁ := D.ops.Pkernel N s t') (P₂ := D.ops.Pkernel N s t) (Q := Td)
    hP₁m hP₂m hTdm hP₁b hP₂b hTdb
  have hpair_goal : kernelPairing μ0 (D.ops.Pkernel N s t') Td -
      kernelPairing μ0 (D.ops.Pkernel N s t) Td =
      kernelPairing μ0 (qKernelD D N s t t') Td := by
    have hq : qKernelD D N s t t' =
        fun z z' => D.ops.Pkernel N s t' z z' - D.ops.Pkernel N s t z z' := rfl
    rw [hq]
    exact hpair_diff
  have hquad := pairKernelAverage_sub_e4
    (exactCoulombBackwardTruncatedQuadraticKernel D N s t')
    (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z
  have hquad_goal : pairKernelAverage
        (exactCoulombBackwardTruncatedQuadraticKernel D N s t') Z -
      pairKernelAverage
        (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z =
      pairKernelAverage
        (fun z z' =>
          kernelComposition (vlasovMeasure f s) (physIncrementKernel D N s t t')
              (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
            kernelComposition (vlasovMeasure f s)
              (transposedKernel
                (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
              (physIncrementKernel D N s t t') z z') Z := by
    rw [hquad]
    apply congrArg (fun P : Phase → Phase → ℝ => pairKernelAverage P Z)
    funext z z'
    exact exactCoulombBackwardTruncatedQuadraticKernel_sub D hN1 hs0 ht0 ht'0 z z'
  have hfree := exactCoulombFreeTransportTerm_sub D hN1 hTpos hT hs ht ht' Z
  calc
    exactCoulombBackwardErrorTruncated D T N s t' Z -
        exactCoulombBackwardErrorTruncated D T N s t Z
        = (exactCoulombFreeTransportTerm D T N s t' Z -
              exactCoulombFreeTransportTerm D T N s t Z) +
            (exactCoulombTruncatedForceTerm D N s t' Z -
              exactCoulombTruncatedForceTerm D N s t Z) +
            (kernelPairing μ0 (D.ops.Pkernel N s t') Td -
              kernelPairing μ0 (D.ops.Pkernel N s t) Td) +
            (pairKernelAverage
                (exactCoulombBackwardTruncatedQuadraticKernel D N s t') Z -
              pairKernelAverage
                (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) := by
          unfold exactCoulombBackwardErrorTruncated exactCoulombTruncatedTransportOperator
          ring
    _ = exactCoulombFreeTransportTermIncrement D T N s t t' Z +
          (exactCoulombTruncatedForceTerm D N s t' Z -
            exactCoulombTruncatedForceTerm D N s t Z) +
          kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
            (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s) +
          pairKernelAverage
            (fun z z' =>
              kernelComposition (vlasovMeasure f s) (physIncrementKernel D N s t t')
                  (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
                kernelComposition (vlasovMeasure f s)
                  (transposedKernel
                    (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
                  (physIncrementKernel D N s t t') z z') Z := by
          rw [hfree, hpair_goal, hquad_goal]

/-- The same physical increment decomposition with the force difference
written as repeated-pair plus distinct-triple kernels of `beG Q`. -/
theorem exactCoulombBackwardErrorTruncated_sub_eq_pairs_triples
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    (Z : Config N) :
    exactCoulombBackwardErrorTruncated D T N s t' Z -
        exactCoulombBackwardErrorTruncated D T N s t Z =
      exactCoulombFreeTransportTermIncrement D T N s t t' Z +
        (forceRepeatedPairSum (beG (physIncrementKernel D N s t t'))
            (truncatedForceKernel χ (exactTruncationScale N)) N Z +
          tripleDotSum (beG (physIncrementKernel D N s t t'))
            (truncatedForceKernel χ (exactTruncationScale N)) N Z) +
        kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
          (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s) +
        pairKernelAverage
          (fun z z' =>
            kernelComposition (vlasovMeasure f s) (physIncrementKernel D N s t t')
                (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
              kernelComposition (vlasovMeasure f s)
                (transposedKernel
                  (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
                (physIncrementKernel D N s t t') z z') Z := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  have hQeq : (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z' -
        exactCoulombPhysicalKernel D N t s z z') = physIncrementKernel D N s t t' := by
    funext z z'
    exact (physIncrementKernel_eq_sub D N s t t' z z').symm
  have hforce := exactCoulombTruncatedForceTerm_sub_eq_repeated_add_triple
    D hN hs0 ht0 ht'0 Z
  have hforce' : exactCoulombTruncatedForceTerm D N s t' Z -
      exactCoulombTruncatedForceTerm D N s t Z =
      forceRepeatedPairSum (beG (physIncrementKernel D N s t t'))
          (truncatedForceKernel χ (exactTruncationScale N)) N Z +
        tripleDotSum (beG (physIncrementKernel D N s t t'))
          (truncatedForceKernel χ (exactTruncationScale N)) N Z := by
    simpa [hQeq] using hforce
  rw [exactCoulombBackwardErrorTruncated_sub_decomp D hN hTpos hT hs ht ht' Z, hforce']

end RieszChaos.ProofsB.E4Inc
