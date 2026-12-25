module
public import RieszChaos.ProofsB.ExactCoulombIdentityFrame
public import RieszChaos.ProofsB.ExactCoulombIdentityTrace
public import RieszChaos.ProofsB.SoftMeasureBochner
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs

/-- The integrated backward identity for the exact-Coulomb backward error
along the exact particle flow, in the form needed to compare with
`exactCoulombRHS`.  This is the deterministic telescoping step of
`eq:backward` (TeX 3361–3366) specialised to `D.ops`: integrating
`exactCoulombBackwardError` over the initial time gives
`exactCoulombRHS`, plus the symmetrised linearised pair integral, minus the
quadratic pair integral. -/
def ExactCoulombBackwardTelescopes {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) : Prop :=
  ∀ Z0 : Config N, IsCollisionFree Z0 →
    (∫ s in (0 : ℝ)..T,
        exactCoulombBackwardError D T N s T (D.S N s Z0)) =
      exactCoulombRHS D N T Z0
      + (∫ s in (0 : ℝ)..T,
          pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0))
      - (∫ s in (0 : ℝ)..T,
          pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s T)
            (D.S N s Z0))

/-- Deterministic residual formula for the exact-Coulomb identity, reduced to
the integrated backward identity `hTel`. -/
theorem exactCoulomb_residual_formula_of_telescopes
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hTel : ExactCoulombBackwardTelescopes D T N)
    {Z0 : Config N} (hZ : IsCollisionFree Z0) :
    exactCoulombLambda (D.S N) f T Z0 - exactCoulombRHS D N T Z0 =
      (∫ s in (0 : ℝ)..T,
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            inner ℝ (velocityScore f s ((D.S N s Z0) i))
              (rieszField 2 f s (position ((D.S N s Z0) i))))
      - (∫ s in (0 : ℝ)..T,
          exactCoulombBackwardError D T N s T (D.S N s Z0))
      - (∫ s in (0 : ℝ)..T,
          pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s T)
            (D.S N s Z0)) := by
  have hN0 : 0 < N := by omega
  have hBcont : ContinuousOn (fun s : ℝ =>
      pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0))
      (Set.Icc 0 T) := continuousOn_pairKernelAverage_bKernel_along D hT hZ
  have hBint : IntervalIntegrable (fun s : ℝ =>
      pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0))
      volume 0 T := hBcont.intervalIntegrable_of_Icc hTpos.le
  have hopcont : ContinuousOn (fun s : ℝ =>
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        inner ℝ (velocityScore f s ((D.S N s Z0) i))
          (rieszField 2 f s (position ((D.S N s Z0) i)))) (Set.Icc 0 T) :=
    continuousOn_oneParticleTerm_along D hT hZ
  have hopint : IntervalIntegrable (fun s : ℝ =>
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        inner ℝ (velocityScore f s ((D.S N s Z0) i))
          (rieszField 2 f s (position ((D.S N s Z0) i)))) volume 0 T :=
    hopcont.intervalIntegrable_of_Icc hTpos.le
  have hΛ := exactCoulombLambda_eq_integral D hN0 hTpos hT hZ
  have hΛsplit : exactCoulombLambda (D.S N) f T Z0 =
      - (∫ s in (0 : ℝ)..T,
          pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0)) +
      (∫ s in (0 : ℝ)..T,
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            inner ℝ (velocityScore f s ((D.S N s Z0) i))
              (rieszField 2 f s (position ((D.S N s Z0) i)))) := by
    rw [hΛ]
    have hadd := intervalIntegral.integral_add hBint.neg hopint
    have hneg : (∫ s in (0 : ℝ)..T,
        - pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0)) =
        -∫ s in (0 : ℝ)..T,
          pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0) :=
      intervalIntegral.integral_neg
    have hfun : (fun s : ℝ =>
        (- pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0) +
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            inner ℝ (velocityScore f s ((D.S N s Z0) i))
              (rieszField 2 f s (position ((D.S N s Z0) i))))) =
        ((fun s : ℝ =>
            - pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0)) +
          (fun s : ℝ =>
            (N : ℝ)⁻¹ * ∑ i : Fin N,
              inner ℝ (velocityScore f s ((D.S N s Z0) i))
                (rieszField 2 f s (position ((D.S N s Z0) i))))) := rfl
    rw [hfun]
    have h1 : (∫ s in (0 : ℝ)..T,
        ((fun s : ℝ => - pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0)) +
          (fun s : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin N,
            inner ℝ (velocityScore f s ((D.S N s Z0) i))
              (rieszField 2 f s (position ((D.S N s Z0) i))))) s) =
        (∫ s in (0 : ℝ)..T,
          - pairKernelAverage (bKernel (linearisedKernel 2 f) s) (D.S N s Z0)) +
        ∫ s in (0 : ℝ)..T,
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            inner ℝ (velocityScore f s ((D.S N s Z0) i))
              (rieszField 2 f s (position ((D.S N s Z0) i))) := by
      simpa [Pi.add_apply] using hadd
    rw [h1, hneg]
  have hTel' := hTel Z0 hZ
  rw [hΛsplit, hTel']
  ring

/-! ## Explicit open estimates for the probabilistic step -/

/-- The empirical one-particle score-field term of the exact-Coulomb
likelihood derivative. -/
noncomputable def exactCoulombOneParticleTerm {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s : ℝ)
    (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    inner ℝ (velocityScore f s (Z i))
      (rieszField 2 f s (position (Z i)))

/-- `L¹(G_s)` bound for the one-particle score-field term, uniformly in
`s ∈ [0,T]`, of order `N^{-1/2}`. -/
def ExactCoulombOneParticleL1Bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    (∫⁻ Z : Config N,
        ENNReal.ofReal |exactCoulombOneParticleTerm D N s Z|
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal (C / Real.sqrt (N : ℝ))

/-- `L¹(G_s)` version of the frozen truncated terminal-supremum bound.  It
follows from `exactCoulomb_softerror_bound_truncated` since `G_s` is a
probability measure (L¹ ≤ L²). -/
def ExactCoulombTruncatedSupL1Bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∫⁻ Z : Config N,
          exactCoulombBackwardErrorTruncatedInnerSup D T N s Z
          ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C * exactCoulombErrorFactorLog σ N k)

/-- The frozen discarded terminal-supremum `L¹(G_s)` bound. -/
def ExactCoulombDiscardedSupL1Bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      exactCoulombBackwardErrorDiscL1 D T N s ≤
        ENNReal.ofReal (C * exactCoulombDiscardFactorLog σ N k)

/-- `L¹(G_s)` bound for the physical truncated quadratic kernel pair average
`B_N(P^d(T^a-T^d)+(T^a-T^d)^*P^d)`, derived from the frozen projection
estimates by measure-preserving pullback and the centred pair-statistic
second-moment bound. -/
def ExactCoulombTruncatedQuadraticAvgBound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫⁻ Z : Config N,
          ENNReal.ofReal
            |pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z|
          ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C * softCutoffScale σ N * Real.sqrt (softLogScale σ N))

/-- `L¹(G_s)` bound for the physical discarded quadratic kernel pair average
`B_N(P^d(T-T^a)+(T-T^a)^*P^d)`, of order `a/d` (hence within the discarded
budget `a d^{-3}`). -/
def ExactCoulombDiscardedQuadraticAvgBound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∫⁻ Z : Config N,
          ENNReal.ofReal
            |pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z|
          ∂(productLaw f s N)) ≤
        ENNReal.ofReal (C * exactTruncationScale N / softCutoffScale σ N)

/-- The stopped change-of-measure inequality `eq:stop` for the exact
Coulomb likelihood and exact flow: on the event `s ≤ τ_γ`, the likelihood
`Λ_{N,s}` is at most `γ log N`, so before stopping the law is bounded by
`N^γ G_s`. -/
def ExactCoulombStoppedChangeOfMeasure {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (T γ : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
    ∀ (h : Config N → ℝ), Measurable h → (∀ Z : Config N, 0 ≤ h Z) →
      (∫⁻ Z0 : Config N,
          ENNReal.ofReal
            (if s ≤ softFirstPassage
                (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
                (γ * Real.log (N : ℝ)) T
              then h (D.S N s Z0) else 0)
          ∂(initialProductLaw (f 0) N)) ≤
        ENNReal.ofReal ((N : ℝ) ^ γ) *
          (∫⁻ Z : Config N, ENNReal.ofReal (h Z) ∂(productLaw f s N))

end RieszChaos.ProofsB
