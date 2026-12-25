module

public import RieszChaos.ProofsB.E4Free.E4FreeTransportCancel
public import RieszChaos.ProofsB.E4Free.E4FreeTimePhys
public import RieszChaos.ProofsB.E4Inc.E4TripleProjection
public import RieszChaos.ProofsB.E4Inc.E4QuadBlock
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinal
public import RieszChaos.ProofsB.E4Inc.E4IncForceSplit
public import RieszChaos.ProofsB.E4Free.E4FreeQuadDecompA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Algebraic decomposition of the free-transport/quadratic remainder after
cancelling the soft-cutoff composition kernel.  The remainder equals the
truncated composition block `(2/N) S_a`, the sharp repeated-pair residual,
minus the field term at cutoff `a`, and minus `N` times the repeated-pair
sum against the difference `E - E^a` between the full and regularised
Riesz fields. -/
theorem physIncFreeQuadRemainder_eq_decomp
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T)
    (ht' : t' ∈ Set.Icc t T) (Z : Config N) :
    physIncFreeQuadRemainder D T N s t t' Z =
      (2 / (N : ℝ)) * pairKernelAverage
          (physIncCompKernel D N s t t' (exactTruncationScale N)) Z -
        (N : ℝ) * forceRepeatedPairSum
          (beG (physIncrementKernel D N s t t'))
          (fun x _ : Phase => rieszField 2 f s (position x) -
            regularisedRieszField 2 χ (exactTruncationScale N) f s (position x)) N Z -
        forceRepeatedPairSum
          (beG (physIncrementKernel D N s t t'))
          (forceFieldKernel χ f (exactTruncationScale N) s) N Z +
        physIncRepeatedPairResidual D N s t t' Z := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht0' : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let g : Phase → Phase → Pos := beG Q
  let a : ℝ := exactTruncationScale N
  let d : ℝ := softCutoffScale σ N
  let μ : Measure Phase := vlasovMeasure f s
  let F : Phase → Phase → Pos := forceFieldKernel χ f a s
  let Efull : Phase → Phase → Pos :=
    fun x _ : Phase => rieszField 2 f s (position x)
  let δE : Phase → Phase → Pos :=
    fun x _ : Phase => rieszField 2 f s (position x) -
      regularisedRieszField 2 χ a f s (position x)
  let L : Phase → Phase → Pos :=
    fun x y : Phase => regularisedForceKernel 2 χ a f s x y
  have ha : 0 < a := exactTruncationScale_pos (by omega : 0 < N)
  obtain ⟨Cb, hCb0, hCb⟩ := physIncrementKernel_beG_bound (D := D) (N := N) hN1
  have hd0 : 0 < d := softCutoffScale_pos (by omega : 0 < N)
  have hQg_bd : ∀ z z' : Phase, ‖g z z'‖ ≤ Cb / d ^ 3 := by
    intro z z'
    simpa only [Q, g, d] using hCb s hs0 t ht0 t' ht0' z z'
  -- free transport term
  have hfree0 := exactCoulombFreeTransportTermIncrement_eq D hN hTpos hT hs ht ht' Z
  have hfree_eq : exactCoulombFreeTransportTermIncrement D T N s t t' Z =
      pairKernelAverage (physIncCompKernel D N s t t' d) Z -
        (N : ℝ) * forceRepeatedPairSum g Efull N Z := by
    simpa only [Q, g, d, Efull] using hfree0
  -- triple projection split
  have hts_raw := tripleDotSum_eq_centred_add_pair (N := N) hN μ (beG Q) L Z
  have hts : tripleDotSum (beG Q) L N Z =
      indeA (fun x y z : Phase => tripleDotKernel (beG Q) L x y z -
        RieszChaos.ProofsB.inde_q μ (tripleDotKernel (beG Q) L) y z) N Z +
      (((N : ℝ) - 2) / (N : ℝ)) * pairKernelAverage
        (fun x y : Phase =>
          physIncTripleProjKernel D N s t t' x y +
            physIncTripleProjKernel D N s t t' y x) Z := by
    simpa only [Q, g, μ, L, physIncTripleProjKernel] using hts_raw
  -- quadratic composition kernel
  have hquad : pairKernelAverage (physIncQuadKernel D N s t t') Z =
      pairKernelAverage
        (fun z z' : Phase =>
          kernelComposition μ Q
              (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
            kernelComposition μ
              (transposedKernel
                (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s)) Q z z')
        Z := by
    apply congrArg (fun P : Phase → Phase → ℝ => pairKernelAverage P Z)
    funext z z'
    have h := exactCoulombBackwardTruncatedQuadraticKernel_sub D hN1 hs0 ht0 ht0' z z'
    simpa only [physIncQuadKernel, Q, μ] using h
  -- exact cancellation identity
  have htq_raw := triple_add_quad_eq_residual_add_compSym D hN hs0 ht0 ht0' hQg_bd Z
  have htq : tripleDotSum (beG Q) L N Z +
      pairKernelAverage
        (fun z z' : Phase =>
          kernelComposition μ Q
              (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
            kernelComposition μ
              (transposedKernel
                (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s)) Q z z')
        Z =
      indeA (fun x y z : Phase => tripleDotKernel (beG Q) L x y z -
        RieszChaos.ProofsB.inde_q μ (tripleDotKernel (beG Q) L) y z) N Z +
      pairKernelAverage
        (fun x y : Phase =>
          (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y -
            physIncCompKernel D N s t t' d x y) Z := by
    simpa only [Q, g, μ, a, d, L] using htq_raw
  have hpair_quad :
      pairKernelAverage (physIncQuadKernel D N s t t') Z +
        (((N : ℝ) - 2) / (N : ℝ)) * pairKernelAverage
          (fun x y : Phase =>
            physIncTripleProjKernel D N s t t' x y +
              physIncTripleProjKernel D N s t t' y x) Z =
      (2 / (N : ℝ)) * pairKernelAverage
          (physIncCompKernel D N s t t' a) Z -
        pairKernelAverage
          (physIncCompKernel D N s t t' d) Z := by
    have h1 := htq
    rw [← hquad] at h1
    rw [hts] at h1
    have hsub := pairKernelAverage_sub_e4 (N := N)
      (fun x y : Phase =>
        (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y)
      (physIncCompKernel D N s t t' d) Z
    have hmul := pairKernelAverage_const_mul_e4 (N := N) (2 / (N : ℝ))
      (physIncCompKernel D N s t t' a) Z
    rw [← hsub, hmul] at h1
    linarith
  -- pair-block linearity
  have hblock : pairKernelAverage (physIncPairBlockKernel D N s t t') Z =
      (((N : ℝ) - 1) / (N : ℝ)) *
          pairKernelAverage (physIncFieldSymKernel D N s t t') Z +
        (((N : ℝ) - 2) / (N : ℝ)) * pairKernelAverage
          (fun x y : Phase =>
            physIncTripleProjKernel D N s t t' x y +
              physIncTripleProjKernel D N s t t' y x) Z +
        pairKernelAverage (physIncQuadKernel D N s t t') Z := by
    have hfun : physIncPairBlockKernel D N s t t' =
        fun x y : Phase =>
          ((((N : ℝ) - 1) / (N : ℝ)) * physIncFieldSymKernel D N s t t' x y +
            (((N : ℝ) - 2) / (N : ℝ)) *
              (physIncTripleProjKernel D N s t t' x y +
                physIncTripleProjKernel D N s t t' y x)) +
            physIncQuadKernel D N s t t' x y := by
      funext x y
      rfl
    rw [hfun, pairKernelAverage_add', pairKernelAverage_add',
      pairKernelAverage_const_mul', pairKernelAverage_const_mul']
  -- field term identity
  have hfield : (((N : ℝ) - 1) / (N : ℝ)) *
      pairKernelAverage (physIncFieldSymKernel D N s t t') Z =
      ((N : ℝ) - 1) * forceRepeatedPairSum g F N Z := by
    have hfr := forceRepeatedPairSum_eq_inv_pairKernelAverage_symm (N := N) g F Z
    have hfun : (fun x y : Phase =>
        inner ℝ (g x y) (F x y) + inner ℝ (g y x) (F y x)) =
        physIncFieldSymKernel D N s t t' := by
      funext x y
      rfl
    rw [hfun] at hfr
    rw [hfr, div_eq_mul_inv]
    have hNne : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hblock' : pairKernelAverage (physIncPairBlockKernel D N s t t') Z =
      ((N : ℝ) - 1) * forceRepeatedPairSum g F N Z +
        (2 / (N : ℝ)) * pairKernelAverage
          (physIncCompKernel D N s t t' a) Z -
        pairKernelAverage (physIncCompKernel D N s t t' d) Z := by
    rw [hblock, hfield]
    linarith
  -- split the full field into regularised plus difference
  have hEfull_eq : Efull = fun x y : Phase => F x y + δE x y := by
    funext x y
    dsimp [Efull, F, δE, forceFieldKernel]
    abel
  have hforceE : forceRepeatedPairSum g Efull N Z =
      forceRepeatedPairSum g F N Z + forceRepeatedPairSum g δE N Z := by
    rw [hEfull_eq]
    exact forceRepeatedPairSum_add_right g F δE Z
  have hfree' : exactCoulombFreeTransportTermIncrement D T N s t t' Z =
      pairKernelAverage (physIncCompKernel D N s t t' d) Z -
        (N : ℝ) * forceRepeatedPairSum g F N Z -
        (N : ℝ) * forceRepeatedPairSum g δE N Z := by
    rw [hfree_eq, hforceE]
    ring
  -- assemble
  simp only [physIncFreeQuadRemainder]
  rw [hfree', hblock']
  simp only [Q, g, a, d, F, δE]
  ring

end RieszChaos.ProofsB.E4Inc
