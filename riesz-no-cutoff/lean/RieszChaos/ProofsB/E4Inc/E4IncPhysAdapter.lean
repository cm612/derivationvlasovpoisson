module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysTriple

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

lemma pairKernelAverage_add' {N : ℕ} (P Q : Phase → Phase → ℝ) (W : Config N) :
    pairKernelAverage (fun x y : Phase => P x y + Q x y) W =
      pairKernelAverage P W + pairKernelAverage Q W := by
  unfold pairKernelAverage
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i < j <;> simp [h]

lemma pairKernelAverage_const_mul' {N : ℕ} (c : ℝ) (P : Phase → Phase → ℝ)
    (W : Config N) :
    pairKernelAverage (fun x y : Phase => c * P x y) W =
      c * pairKernelAverage P W := by
  unfold pairKernelAverage
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
      if i < j then c * P (W i) (W j) else 0) =
      c * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then P (W i) (W j) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;> simp [h]
  rw [hsum]
  ring

lemma forceRepeatedPairSum_eq_inv_pairKernelAverage_symm {N : ℕ}
    (g L : Phase → Phase → Pos) (W : Config N) :
    forceRepeatedPairSum g L N W =
      (N : ℝ)⁻¹ * pairKernelAverage
        (fun x y : Phase => inner ℝ (g x y) (L x y) + inner ℝ (g y x) (L y x)) W := by
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
  have hpair := pairKernelAverage_symm_ordered h W
  have hforce : forceRepeatedPairSum g L N W =
      ((N : ℝ)⁻¹) ^ 2 * ∑ j : Fin N, ∑ k : Fin N,
        if j ≠ k then h (W j) (W k) else 0 := rfl
  rw [hforce, hpair]
  ring

/-- Grouped decomposition of the physical truncated-error increment into the
free-transport/quadratic remainder, the two empirical repeated-pair
projections, the centred triple residual, and the constant pairing/mean
balance. -/
theorem exactCoulombBackwardErrorTruncated_sub_eq_grouped
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    {Mg : ℝ} (hQg_bd : ∀ z z' : Phase,
      ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (Z : Config N) :
    let μ := vlasovMeasure f s
    let Q := physIncrementKernel D N s t t'
    let g : Phase → Phase → Pos := beG Q
    let a : ℝ := exactTruncationScale N
    let L : Phase → Phase → Pos :=
      fun x y : Phase => regularisedForceKernel 2 χ a f s x y
    let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
    let ER : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (Z i)
    let EC : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (Z i)
    let ML : ℝ := pairOverallMean μ h
    let mc : Phase → Phase → Phase → ℝ :=
      fun x y z => tripleDotKernel g L x y z -
        RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L) y z
    let pairTerm : ℝ := (((N : ℝ) - 1) / (N : ℝ)) * ML +
      kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
        (regularisedPulledBackKernel 2 χ a f D.Φ s)
    exactCoulombBackwardErrorTruncated D T N s t' Z -
        exactCoulombBackwardErrorTruncated D T N s t Z =
      physIncFreeQuadRemainder D T N s t t' Z +
        (((N : ℝ) - 1) / (N : ℝ)) * ER +
        (((N : ℝ) - 1) / (N : ℝ)) * EC +
        indeA mc N Z + pairTerm := by
  intro μ Q g a L h ER EC ML mc pairTerm
  have hN1 : 1 ≤ N := by omega
  -- time membership in the soft interval
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  have hQcd : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) :=
    physIncrementKernel_contDiff D hs0 ht0 ht'0
  have ha : 0 < a := by
    dsimp [a]
    exact exactTruncationScale_pos (by omega)
  have ha1 : a ≤ 1 := by
    dsimp [a]
    exact exactTruncationScale_le_one hN1
  -- field repeated pair as a pair average
  have hfield := congrArg (fun x : ℝ => ((N : ℝ) - 1) * x)
    (forceRepeatedPairSum_eq_inv_pairKernelAverage_symm (N := N)
      (beG Q) (forceFieldKernel χ f a s) Z)
  have hfield' : ((N : ℝ) - 1) *
      forceRepeatedPairSum (beG Q) (forceFieldKernel χ f a s) N Z =
      ((N : ℝ) - 1) / (N : ℝ) *
        pairKernelAverage (physIncFieldSymKernel D N s t t') Z := by
    have h1 := forceRepeatedPairSum_eq_inv_pairKernelAverage_symm (N := N)
      (beG Q) (forceFieldKernel χ f a s) Z
    have hfun : (fun x y : Phase =>
        inner ℝ (beG Q x y) (forceFieldKernel χ f a s x y) +
          inner ℝ (beG Q y x) (forceFieldKernel χ f a s y x)) =
        physIncFieldSymKernel D N s t t' := by
      funext x y
      rfl
    rw [h1, hfun]
    rw [div_eq_mul_inv]
    ring
  -- quadratic kernel increment
  have hquad_eq : pairKernelAverage (fun z z' : Phase =>
      kernelComposition (vlasovMeasure f s) (physIncrementKernel D N s t t')
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) z z' +
        kernelComposition (vlasovMeasure f s)
          (transposedKernel
            (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s))
          (physIncrementKernel D N s t t') z z') Z =
      pairKernelAverage (physIncQuadKernel D N s t t') Z := by
    apply congrArg (fun P : Phase → Phase → ℝ => pairKernelAverage P Z)
    funext z z'
    exact (exactCoulombBackwardTruncatedQuadraticKernel_sub D hN1 hs0 ht0 ht'0 z z').symm
  -- triple split
  have htriple := tripleDotSum_eq_centred_add_pair (N := N) hN μ (beG Q) L Z
  -- repeated pair residual decomposition
  have hres : forceRepeatedPairSum g L N Z =
      physIncRepeatedPairResidual D N s t t' Z +
        (((N : ℝ) - 1) / (N : ℝ)) * (ER + EC + ML) := by
    dsimp [physIncRepeatedPairResidual, ER, EC, ML, h, g, L, Q, a, μ]
    ring
  -- pair block linearity
  have hblock : pairKernelAverage (physIncPairBlockKernel D N s t t') Z =
      (((N : ℝ) - 1) / (N : ℝ)) *
          pairKernelAverage (physIncFieldSymKernel D N s t t') Z +
        (((N : ℝ) - 2) / (N : ℝ)) *
          pairKernelAverage (fun y z : Phase =>
            physIncTripleProjKernel D N s t t' y z +
              physIncTripleProjKernel D N s t t' z y) Z +
        pairKernelAverage (physIncQuadKernel D N s t t') Z := by
    have hfun : physIncPairBlockKernel D N s t t' = fun x y : Phase =>
        ((((N : ℝ) - 1) / (N : ℝ)) * physIncFieldSymKernel D N s t t' x y +
          (((N : ℝ) - 2) / (N : ℝ)) *
            (physIncTripleProjKernel D N s t t' x y +
              physIncTripleProjKernel D N s t t' y x)) +
          physIncQuadKernel D N s t t' x y := by
      funext x y
      rfl
    rw [hfun, pairKernelAverage_add', pairKernelAverage_add',
      pairKernelAverage_const_mul', pairKernelAverage_const_mul']
  -- cancellation of the repeated-pair mean with the pairing
  have hMLpair := physIncrement_pairOverallMean_eq_neg_kernelPairing D hN1 hs0 ht0 ht'0 ha hQg_bd
  have hpairTerm : pairTerm =
      kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
        (regularisedPulledBackKernel 2 χ a f D.Φ s) / (N : ℝ) := by
    dsimp [pairTerm, ML]
    rw [hMLpair]
    have hNne : (N : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  -- assemble
  simp only [physIncFreeQuadRemainder]
  rw [exactCoulombBackwardErrorTruncated_sub_eq_pairs_triples D hN hTpos hT hs ht ht' Z]
  rw [truncatedForce_forceRepeatedPair_add_triple_split (N := N) hN Q a s Z]
  rw [hfield', hres, htriple, hquad_eq, hblock, hpairTerm]
  have hML' : ML = -kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
      (regularisedPulledBackKernel 2 χ a f D.Φ s) := by
    simpa [ML, μ, Q, g, L, h] using hMLpair
  rw [hML']
  dsimp only [μ, Q, g, a, L, h, mc, physIncTripleProjKernel]
  have hNne : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring


lemma lintegral_sq_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : Ω → ℝ) (A : ℝ) (hgm : AEMeasurable g μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (h : ∫ x, g x ^ 2 ∂μ ≤ A) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ ≤ ENNReal.ofReal A := by
  rw [← ofReal_integral_eq_lintegral_ofReal hg2
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

lemma rpow_sq_eq' {x p : ℝ} (hx : 0 < x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [sq, ← Real.rpow_add hx p p]
  congr 1
  ring

lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 2 = x ^ (-1 : ℝ) := by
  rw [rpow_sq_eq' hx]
  congr 1
  norm_num

lemma rpow_neg_one_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-1 : ℝ)) ^ 2 = x ^ (-2 : ℝ) := by
  rw [rpow_sq_eq' hx]
  congr 1
  norm_num

lemma inv_eq_rpow_neg_one {x : ℝ} (hx : 0 < x) :
    x⁻¹ = x ^ (-1 : ℝ) :=
  (Real.rpow_neg_one x).symm
