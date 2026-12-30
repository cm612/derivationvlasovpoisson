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
# The conclusion of the logarithmic law for the regularised Coulomb force

The two definitions used by the statement `theorem_soft` (Theorem 19, TeX 3020-3039), in a file of their own so that the
proof can be imported by `RieszChaos.Soft.TheoremSoft`.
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

end RieszChaos
