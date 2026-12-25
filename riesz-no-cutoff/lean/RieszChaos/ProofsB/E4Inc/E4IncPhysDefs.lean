module

public import RieszChaos.ProofsB.E4Inc.E4IncClosureAll
public import RieszChaos.ProofsB.E3Grad.E3GradClosing
public import RieszChaos.ProofsB.M2TruncatedL2Reduction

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

/-- The two-particle projection of the three-particle kernel
`⟨beG Q(z₁,z₂), regularisedForceKernel z₁ z₃⟩` integrated in its first
argument (the `inde_q` kernel of `E4IncTriple`). -/
noncomputable def physIncTripleProjKernel
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ) :
    Phase → Phase → ℝ :=
  fun y z =>
    RieszChaos.ProofsB.inde_q (vlasovMeasure f s)
      (tripleDotKernel (beG (physIncrementKernel D N s t t'))
        (fun x y : Phase =>
          regularisedForceKernel 2 χ (exactTruncationScale N) f s x y)) y z

/-- Symmetrised one-variable field term of the truncated-force split
`K^a = regularisedForceKernel + forceFieldKernel`. -/
noncomputable def physIncFieldSymKernel
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ)
    (x y : Phase) : ℝ :=
  inner ℝ (beG (physIncrementKernel D N s t t') x y)
      (forceFieldKernel χ f (exactTruncationScale N) s x y) +
    inner ℝ (beG (physIncrementKernel D N s t t') y x)
      (forceFieldKernel χ f (exactTruncationScale N) s y x)

/-- The quadratic-kernel increment (difference of the truncated backward
quadratic kernels at `t'` and `t`). -/
noncomputable def physIncQuadKernel
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ)
    (z z' : Phase) : ℝ :=
  exactCoulombBackwardTruncatedQuadraticKernel D N s t' z z' -
    exactCoulombBackwardTruncatedQuadraticKernel D N s t z z'

/-- The combined two-particle pair block: field repeated-pair term, the
two-particle projection of the three-particle sum, and the quadratic-kernel
increment.  The coefficients are those of the ordered-pair decompositions. -/
noncomputable def physIncPairBlockKernel
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ) :
    Phase → Phase → ℝ :=
  fun x y =>
    (((N : ℝ) - 1) / (N : ℝ)) * physIncFieldSymKernel D N s t t' x y +
      (((N : ℝ) - 2) / (N : ℝ)) *
        (physIncTripleProjKernel D N s t t' x y +
          physIncTripleProjKernel D N s t t' y x) +
      physIncQuadKernel D N s t t' x y

/-- The centred residual of the repeated-pair sum of the regularised force
kernel, after subtracting the two one-particle projections and the overall
mean (the `res` of `E4IncRepeatedPair`). -/
noncomputable def physIncRepeatedPairResidual
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ)
    (Z : Config N) : ℝ :=
  let μ := vlasovMeasure f s
  let Q := physIncrementKernel D N s t t'
  let g : Phase → Phase → Pos := beG Q
  let L : Phase → Phase → Pos :=
    fun x y : Phase => regularisedForceKernel 2 χ (exactTruncationScale N) f s x y
  let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
  forceRepeatedPairSum g L N Z -
    (((N : ℝ) - 1) / (N : ℝ)) *
      ((N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (Z i) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (Z i) +
        pairOverallMean μ h)

/-- The part of the truncated-error increment left to the analytic
free-transport/quadratic input: free transport, the combined pair block, and
the centred repeated-pair residual. -/
noncomputable def physIncFreeQuadRemainder
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) (s t t' : ℝ)
    (Z : Config N) : ℝ :=
  exactCoulombFreeTransportTermIncrement D T N s t t' Z +
    pairKernelAverage (physIncPairBlockKernel D N s t t') Z +
    physIncRepeatedPairResidual D N s t t' Z

/-- The single explicit analytic hypothesis of the final physical `hInc`
adapter: an `L²` increment bound for the free-transport/quadratic/pair-block
remainder `physIncFreeQuadRemainder`, with the frozen time/scales. -/
def ExactCoulombPhysFreeQuadBound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
      AEMeasurable (fun Z : Config N =>
        physIncFreeQuadRemainder D T N s t t' Z) (productLaw f s N) ∧
      (∫⁻ Z : Config N,
        ENNReal.ofReal ((physIncFreeQuadRemainder D T N s t t' Z) ^ 2)
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal ((C * (1 + Real.log (N : ℝ)) ^ k *
        exactCoulombErrorFactor σ N *
          min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2)

lemma exactTruncationScale_le_one {N : ℕ} (hN : 1 ≤ N) :
    exactTruncationScale N ≤ 1 := by
  unfold exactTruncationScale
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by linarith
  calc (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    _ = 1 := rfl
