module

public import RieszChaos.ProofsB.SoftReverse.Sde3Final
public import RieszChaos.ProofsB.SoftReverse.SdvaDensity
public import RieszChaos.ProofsB.SoftReverse.SdyReverse
public import RieszChaos.ProofsB.SoftReverse.SfcMain
public import RieszChaos.ProofsB.SoftReverse.RvsSoftInput

/-! # Statements of the inputs V1-V3 (prefix `sdvd_`, writer B)

This file fixes the exact statements used by the probabilistic clauses of `RvsSoftInput`:
* `sdvdRevFlow`, `sdvdF`, `sdvdRem`: the reversed flow and the reversed remainder `R̃`
  (right-hand side of `sde3_expansion'` for the reversed data at time `t₀`, at the
  configuration `sdyFlip ∘ Z`);
* named inputs (explicit hypotheses until their files exist): `SdvNoStopStmt` (sdsb_nostop, B4),
  `SdvsbTailStmt` (sdsb_tail, B5), `SdvDevStmt` (V1, the integral bound of the reversed remainder);
* conclusions: `SdvRemStmt` (V2, `sdvd_rem`) and `SdvTailStmt` (V3, `sdvd_tail`), in the form
  consumed by `SdvInputStmt` (sdvc_input). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The flip of a configuration, coordinatewise `sdyFlip`. -/
def sdvdF {N : ℕ} (Z : Config N) : Config N := fun i => sdyFlip (Z i)

/-- The reversed flow `S̃ s Z = sdyFlip ∘ S (-s) (sdyFlip ∘ Z)`. -/
noncomputable def sdvdRevFlow {N : ℕ} (S : ℝ → Config N → Config N) (s : ℝ) (Z : Config N) :
    Config N :=
  sdvdF (S (-s) (sdvdF Z))

/-- The reversed remainder `R̃`: the right-hand side of `sde3_expansion'` for the reversed data
`(sdyRevG t₀ g, sdyRevΦ t₀ Φ)`, the reversed flow `sdvdRevFlow S`, the operator `Ot` at time `t₀`,
evaluated at the configuration `sdyFlip ∘ Z`. -/
noncomputable def sdvdRem {N : ℕ} {C₂ d t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (S : ℝ → Config N → Config N)
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)))
    (Z : Config N) : ℝ :=
  -(∫ s in (0 : ℝ)..t₀, sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
      (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (Ot.P s t₀)
      (sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) s (sdvdF Z)))
    + ∫ s in (0 : ℝ)..t₀, (N : ℝ)⁻¹ * ∑ i : Fin N,
      inner ℝ (velocityScore (sdyRevG t₀ g) s (sdvdRevFlow S s (sdvdF Z) i))
        (regularisedRieszField 2 χ d (sdyRevG t₀ g) s (position (sdvdRevFlow S s (sdvdF Z) i)))

/-- The exponent `γ(σ) = min((1-3σ)/4, 1/80)` of the path-level bounds. -/
noncomputable def sdvdGamma (σ : ℝ) : ℝ := min ((1 - 3 * σ) / 4) (1 / 80)

/-- The good event `{Z | ∀ u ∈ [0,T], Λ_u Z ≤ L}` with `Λ_u Z = pathLogRatio S g fin u Z`. -/
def sdvdGood {N : ℕ} (S : ℝ → Config N → Config N) (g : ℝ → Phase → ℝ) (fin : Phase → ℝ)
    (T L : ℝ) : Set (Config N) :=
  {Z | ∀ u ∈ softTimeInterval T, pathLogRatio S g fin u Z ≤ L}

/-- Standing family hypotheses: the regularised flows and the data `SdyData C` for `N ≥ 1`. -/
def SdvdFam (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds) (T C : ℝ) (f : ℝ → Phase → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) : Prop :=
  (∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) ∧
    (∀ N : ℕ, 1 ≤ N → SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N))

/-- Named input `sdsb_nostop` (B4): the probability that the path log-likelihood reaches the level
`γ log N` at some time in `[0,T]` tends to zero, uniformly for `T ≤ T₁`. -/
def SdvNoStopStmt : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds), 0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ → T ≤ T0 →
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (h : SoftSetup σ T0 χ B f fd)
        (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
          ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
            (initialProductLaw (f 0) N
              {Z | ∃ t ∈ softTimeInterval T,
                sdvdGamma σ * Real.log N ≤ pathLogRatio (S N) (fd N) (f 0) t Z}).toReal ≤ η

/-- Named input `sdsb_tail` (B5): the probability that the path log-likelihood exceeds
`(1/80) log N` at some time in `[0,T]` tends to zero. -/
def SdvsbTailStmt : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds), 0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ → T ≤ T0 →
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (h : SoftSetup σ T0 χ B f fd)
        (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
          ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
            (initialProductLaw (f 0) N
              {Z | ∃ t ∈ softTimeInterval T,
                (1 / 80) * Real.log N < pathLogRatio (S N) (fd N) (f 0) t Z}).toReal ≤ η

/-- **V1 (`sdvb_dev`), as a statement.** For every constant `C₂` of the reversed operators there is
`δ_N → 0` such that, for `N ≥ 2`, `t₀ ∈ (0,T]` and every reversed operator `Ot`, the integral of
`|R̃(S t₀ Z₀)|` over the good event `G = {∀ u ∈ [0,T], Λ_u ≤ γ log N}` is at most `δ_N`.
The measurability clause makes the Markov step of V2 legitimate. -/
def SdvDevStmt : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds), 0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ → T ≤ T0 →
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (h : SoftSetup σ T0 χ B f fd)
        (S : (N : ℕ) → ℝ → Config N → Config N) (C : ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase),
        SdvdFam σ T0 χ B T C f fd S Φ →
          ∀ C₂ : ℝ, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
            ∀ N : ℕ, 2 ≤ N → ∀ t₀ : ℝ, t₀ ∈ Ioc 0 T →
              ∀ Ot : SdyOps C₂ (softCutoffScale σ N) t₀
                (vlasovMeasure (sdyRevG t₀ (fd N)) 0)
                (sdyW χ (softCutoffScale σ N) (sdyRevG t₀ (fd N)) (sdyRevΦ t₀ (Φ N))),
                Measurable (fun Z₀ : Config N => sdvdRem (S N) Ot (S N t₀ Z₀)) ∧
                ∫⁻ Z₀ in sdvdGood (S N) (fd N) (f 0) T (sdvdGamma σ * Real.log N),
                    ENNReal.ofReal |sdvdRem (S N) Ot (S N t₀ Z₀)| ∂(initialProductLaw (f 0) N)
                  ≤ ENNReal.ofReal (δ N)

/-- The link between a reversed-kernel family `K` (as in `RvsSoftInput`), its density `ρ = sdvaRho`
and the reversed remainder family `Rt`: the identity of `sdv3_log`/`sdv4_log`, and `Rt` is the
reversed remainder of an operator `Ot` for `t ∈ (0,T]`, while `Rt = 0` at `t = 0`. -/
def SdvRtLink (σ : ℝ) (T : ℝ) (C C₂ : ℝ) (χ : ℝ → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase) (S : (N : ℕ) → ℝ → Config N → Config N)
    (K : (N : ℕ) → (t : ℝ) → Option (RvsRevKernel (vlasovMeasure (fd N) t) (softLogScale σ N)
        (C * (N : ℝ) ^ σ) C (C * t)))
    (Rt : (N : ℕ) → ℝ → Config N → ℝ) : Prop :=
  (∀ N t r, K N t = some r → ∀ Z : Config N,
      Real.log (sdvaRho (S N) (fd N) t Z)
        = -RieszChaos.m r.𝒞 - pairKernelAverage r.H Z - Rt N t Z) ∧
  (∀ N : ℕ, ∀ Z : Config N, Rt N 0 Z = 0) ∧
  (∀ N : ℕ, ∀ t ∈ Ioc 0 T, ∃ Ot : SdyOps C₂ (softCutoffScale σ N) t
      (vlasovMeasure (sdyRevG t (fd N)) 0)
      (sdyW χ (softCutoffScale σ N) (sdyRevG t (fd N)) (sdyRevΦ t (Φ N))),
      ∀ Z : Config N, Rt N t Z = sdvdRem (S N) Ot Z)

/-- Conclusion V2 (`sdvb_remainder`): uniform in `t ∈ [0,T]` and in every reversed kernel `r` of `K`,
the particle law of the log-density deviation tends to zero. -/
def SdvRemStmt : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds), 0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ → T ≤ T0 →
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (h : SoftSetup σ T0 χ B f fd)
        (S : (N : ℕ) → ℝ → Config N → Config N) (C : ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase),
        SdvdFam σ T0 χ B T C f fd S Φ →
          ∀ C₂ : ℝ, ∀ (K : (N : ℕ) → (t : ℝ) → Option (RvsRevKernel (vlasovMeasure (fd N) t)
                (softLogScale σ N) (C * (N : ℝ) ^ σ) C (C * t)))
              (Rt : (N : ℕ) → ℝ → Config N → ℝ),
            SdvRtLink σ T C C₂ χ fd Φ S K Rt →
            ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
              ∀ t ∈ softTimeInterval T, ∀ r, K N t = some r →
                (particleLaw (S N) (f 0) t
                  {Z | ε < |Real.log (sdvaRho (S N) (fd N) t Z)
                    + RieszChaos.m r.𝒞 + pairKernelAverage r.H Z|}).toReal ≤ η

/-- Conclusion V3 (`sdvb_tail`): uniform in `t ∈ [0,T]` the particle law of
`{(1/40) log N < log ρ_N(t,·)}` tends to zero, with `ρ_N(t,·) = sdvaRho (S N) (fd N) t`. -/
def SdvTailStmt : Prop :=
  ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds), 0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T ≤ T₁ → T ≤ T0 →
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ) (h : SoftSetup σ T0 χ B f fd)
        (S : (N : ℕ) → ℝ → Config N → Config N) (C : ℝ) (Φ : ℕ → ℝ → ℝ → Phase → Phase),
        SdvdFam σ T0 χ B T C f fd S Φ →
          ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ t ∈ softTimeInterval T,
            (particleLaw (S N) (f 0) t
              {Z | (1 / 40) * Real.log (N : ℝ) < Real.log (sdvaRho (S N) (fd N) t Z)}).toReal
              ≤ η

end RieszChaos.ProofsB
