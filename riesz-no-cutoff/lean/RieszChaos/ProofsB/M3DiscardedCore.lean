module

public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The transport-difference part of the discarded exact-Coulomb error. -/
noncomputable def exactCoulombDiscTransportTerm {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) : ℝ :=
  softTransportDerivative T (D.S N)
      (fun r Z => pairKernelAverage
        (fun z z' : Phase =>
          D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z -
    exactCoulombTruncatedTransportOperator D T N s t Z

/-- The pairing-difference part of the discarded exact-Coulomb error. -/
noncomputable def exactCoulombDiscPairingTerm {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) : ℝ :=
  kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
    (fun z z' : Phase =>
      pulledBackKernel 2 f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z')

/-- The discarded quadratic part of the discarded exact-Coulomb error. -/
noncomputable def exactCoulombDiscQuadraticTerm {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (Z : Config N) : ℝ :=
  pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z

/-- **Quantitative pairing bound for the discarded force.**  The pairing of
`Pkernel` with `T_s - T_s^a` (`a = N^{-2/3}`) is bounded by `C a / d`, with
`d = N^{-σ}`, uniformly in `N`, `s,t ∈ [0,T0]`. -/
theorem exactCoulomb_discPairing_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
        |exactCoulombDiscPairingTerm D N s t| ≤
          C * exactTruncationScale N / softCutoffScale σ N := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hΦ : IsSoftVlasovFrameOn T0 f D.Φ := D.frame
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  let Ctail : ℝ := ∫ u in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖
  have hCtail0 : 0 ≤ Ctail :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun u _ => norm_nonneg _)
  refine ⟨Cp * (2 * (Bψ * (Cρ * Ctail))), by positivity, ?_⟩
  intro N hN s hs t ht
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 hΦ hs
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hQ := lintegral_pulledBackKernel_diff_le hχ hf hT0 hΦ hs ha
    hCρ0 hρs hBψ0 hψs hρint
  have hR : tailBallR (exactTruncationScale N) = exactTruncationScale N * Ctail :=
    tailBallR_eq (exactTruncationScale N) ha
  rw [hR] at hQ
  have hP : ∀ z z' : Phase, |D.ops.Pkernel N s t z z'| ≤ Cp / softCutoffScale σ N := by
    intro z z'
    have h := hCp N hN s hs t ht z z'
    simpa [div_eq_mul_inv] using h
  have hA0 : 0 ≤ Cp / softCutoffScale σ N := div_nonneg hCp0 hd.le
  have hB0 : 0 ≤ 2 * (Bψ * (Cρ * (exactTruncationScale N * Ctail))) := by
    have := hCtail0
    positivity
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    measurable_Pkernel_operator D.ops N hs ht
  have hQm : Measurable (Function.uncurry (fun z z' : Phase =>
      pulledBackKernel 2 f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z')) :=
    measurable_pulledBackKernel_diff_soft hχ hf hΦ hs ha.le
  have hpair := abs_kernelPairing_le_of_lintegral (μ := vlasovMeasure f 0)
    hA0 hB0 hPm hQm hP hQ
  refine hpair.trans_eq ?_
  field_simp [hd.ne']

end RieszChaos.ProofsB
