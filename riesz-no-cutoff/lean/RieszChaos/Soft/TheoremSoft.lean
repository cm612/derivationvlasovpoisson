module

public import RieszChaos.Soft.Setup
public import RieszChaos.Soft.Coefficient
public import RieszChaos.Soft.Trajectory
public import RieszChaos.Soft.GaussianApprox
public import RieszChaos.Soft.FractionTV
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The logarithmic law for the regularised Coulomb force (`theo:soft`, B19)

This module states Theorem 19 (`theo:soft`) of
`Coulomb-subcritical-rev1.tex`, TeX 3020–3039, with the regularised setup
of TeX 2986–3018 formalised in `RieszChaos.Soft.Setup` and the coefficient
`I_s`, `β`, `κ` of TeX 3002–3009 formalised in
`RieszChaos.Soft.Coefficient`.

The statement reads, under `SoftSetup σ T0 χ B f fd` (so `0 < σ < 1/3`,
`SmoothCutoff χ`, common interval `[0,T0]`, explicit numerical bounds `B`,
the limiting Coulomb profile `f` and the regularised family
`f^{d_N} = fd N` with `d_N = N^{-σ}` and constants bounded by `B`):

* there is `T ∈ (0,T0]`, depending only on `σ`, `T0`, `χ` and the profile
  bounds (in Lean, chosen after the setup data and before `M`, the flow
  family and `N → ∞`);
* for every `M > 0`, every family of regularised particle flows `S_N` and
  every joint Gaussian limit model `L : SoftGaussianLimit (β) (κ) T M` of
  two independent standard Brownian motions, we have joint weak convergence
  in `C([0,T],ℝ) × C([0,M],ℝ)`:
  * `(Λ_{N,t} - ℓ_N β(t)) / √ℓ_N ⇒ B(2β(t))` on `0 ≤ t ≤ T`,
  * `Λ_{N,u/ℓ_N} ⇒ κ u + B̃(2κ u)` on `0 ≤ u ≤ M`;
* for every such flow family, uniformly in `0 ≤ t ≤ T` and `1 ≤ k ≤ N`,
  `‖F_t^{(k)} - (f_t^{d_N})^{⊗ k}‖_TV =
      2 Φ((k/N) √(ℓ_N β(t)/2)) - 1 + o(1)`,
  formalised by `SoftUniformTVFormula`.

The two process limits are stated as `TendstoInDistribution` of the
`C([0,T],ℝ) × C([0,M],ℝ)`-valued random variables under the initial product
law `f_0^{⊗N}`; the same `N`-family of flows and regularised profiles is
used in both.  `TendstoInDistribution` includes measurability of each
random variable, and `SoftGaussianLimit` carries measurable continuous paths
realising the two independent Brownian motions almost surely.

The theorem is an explicitly OPEN analytic node (`sorry`); all definitions
it mentions are total, all support lemmas it relies on are proved and
axiom-checked, and the remaining open obligations are listed in
`B19_AUDIT.md` (positivity and continuity of the Landau coefficient,
existence and uniqueness of the Brownian model, and the analytic proof of
the two limits and `eq:softTV`).
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace RieszChaos

/-- The joint process-limit conclusion of Theorem 19 for fixed `T, M`, flow
family `S` and independent Brownian model `L`.  Both processes are paired in
the product space `C([0,T],ℝ) × C([0,M],ℝ)`; their laws are taken under the
initial product law `f_0^{⊗N}`. -/
noncomputable def SoftProcessLimitConclusion {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (T M : ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N))
    (L : SoftGaussianLimit (softBeta f) (softKappa f) T M) : Prop :=
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  letI : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    fun N => softInitialProductLaw_isProbability h N
  TendstoInDistribution
    (fun (N : ℕ) (Z : Config N) => softJointPathWithin h (S N) (hS N) Z)
    atTop
    (fun ω => softGaussianPair L ω)
    (fun N : ℕ => initialProductLaw (f 0) N)
    L.μ

/-- The full conclusion of Theorem 19 at a fixed time horizon `T`: the
joint process limits for every `M > 0`, every regularised flow family and
every independent Brownian model, together with the uniform fraction-TV
formula `eq:softTV`. -/
noncomputable def SoftTheoremConclusion {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (T : ℝ) : Prop :=
  (∀ (M : ℝ), 0 < M →
    ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (hS : ∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
      ∀ (L : SoftGaussianLimit (softBeta f) (softKappa f) T M),
        SoftProcessLimitConclusion h T M S hS L) ∧
  (∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (hS : ∀ N : ℕ, IsRegularisedParticleFlow χ (softCutoffScale σ N) (S N)) →
      SoftUniformTVFormula σ (softBeta f) T (f 0) fd S)

/-- **Theorem 19 (`theo:soft`), TeX 3020–3039.**  Under the regularised
setup of TeX 2986–3018, `0 < σ < 1/3`, `0 < T0` and a smooth cutoff `χ`,
there is `T ∈ (0,T0]`, chosen from `σ`, `T0`, `χ` and the explicit profile
bounds `B` alone (before the limiting profile `f` and the regularised
family `fd`), such that for every fixed `M > 0` the joint Gaussian limits
of `(Λ_{N,t} - ℓ_N β(t))/√ℓ_N` and `Λ_{N,u/ℓ_N}` hold in
`C([0,T],ℝ) × C([0,M],ℝ)` with independent standard Brownian motions, and
the uniform total-variation formula `eq:softTV` holds.

This is an explicitly OPEN analytic statement (`sorry`); see `B19_AUDIT.md`
for the declaration map, TeX lines, degenerate cases, and the list of open
support nodes. -/
theorem theorem_soft :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 3 → 0 < T0 → SmoothCutoff χ →
        ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
          ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
            (h : SoftSetup σ T0 χ B f fd),
            SoftTheoremConclusion h T := by
  sorry

end RieszChaos
