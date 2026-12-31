module

public import RieszChaos.Setting.Profile
public import RieszChaos.Variants.ZeroDensityObjects
public import RieszChaos.ProofsB.I1StrongFlat
public import RieszChaos.ProofsB.Target1Closed
public import RieszChaos.ProofsB.I1ZeroEmpirical
public import RieszChaos.ProofsB.FlatAdjoint
public import RieszChaos.Main.TheoremMain
public import RieszChaos.Main.TheoremOverlap
public import RieszChaos.Main.TheoremProcess
public import RieszChaos.Variants.ZeroDensityDefs
public import RieszChaos.ProofsB.ZeroBasis
public import RieszChaos.ProofsB.CutTransport.CutTransportAll
public import RieszChaos.ProofsB.ZeroSub.ZsbCutClosed

/-!
# Product estimates for densities with zeros (`cor:zero`)

This module states Corollary 11 (`cor:zero`) of
`Coulomb-subcritical-rev1.tex`, TeX 2045–2056.  `FlatProfile` removes the
strict positivity and bounded-log-derivative assumptions of `BaseProfile` and
records `eq:flat` for the initial density.  The globally defined
`velocityScore` is zero on `{f_s=0}`.

The subcritical conclusions are `eq:TV`, mutual contiguity, and the empirical
field part of `theo:process`; the Coulomb conclusion is `eq:overlap`.  No
likelihood convergence or strict positivity of a limiting distance is
asserted.  The empirical path and its continuous Gaussian modification are
constructed separately from the likelihood path, so no hidden regularity at
zeros is introduced.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

namespace RieszChaos

/-! ## The statements; their objects are in `ZeroDensityObjects.lean` -/

/-- The flat-profile `eq:TV` (TeX 2051–2053). -/
theorem corollary_zero_tv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    ZeroTVFormula D B S :=
  ProofsB.zsb_close_tv (ProofsB.cut_zero_closed ProofsB.cut_transport_all).2 hα1 hαmax hf S hS D B

/-- Mutual contiguity for flat profiles (TeX 2051–2053). -/
theorem corollary_zero_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) : ZeroMutualContiguity T f S :=
  ProofsB.zsb_close_contiguity (ProofsB.cut_zero_closed ProofsB.cut_transport_all).2 hα1 hαmax hf S hS

/-- The empirical-field part of `cor:zero` (TeX 2051–2053). -/
theorem corollary_zero_process {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ZeroEmpiricalConclusion hf S hS φ D W L ψ :=
  ProofsB.zsb_close_process (ProofsB.cut_zero_closed ProofsB.cut_transport_all).2 hα1 hαmax hf S hS φ D W L ψ

/-- The Coulomb overlap estimate for flat profiles (TeX 2053–2054). -/
theorem corollary_zero_overlap {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile 2 T f) : ZeroOverlapEstimate T f :=
  ProofsB.zsb_corollary_zero_overlap hf (ProofsB.cut_zero_closed ProofsB.cut_transport_all).1

/-- The subcritical form of `cor:zero`. -/
theorem corollary_zero_subcritical {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ZeroSubcriticalConclusion hf S hS φ D B W L ψ := by
  exact ⟨corollary_zero_tv hα1 hαmax hf S hS D B,
    corollary_zero_contiguity hα1 hαmax hf S hS,
    corollary_zero_process hα1 hαmax hf S hS φ D W L ψ⟩

/-- Corollary 11 (`cor:zero`) of `Coulomb-subcritical-rev1.tex`.
For either `α ≤ maxSubcriticalAlpha` or `α = 2`, the corresponding
subcritical conclusions or Coulomb overlap estimate hold.  There is no
likelihood or strict-distance assertion. -/
theorem corollary_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (_hαrange : α ≤ maxSubcriticalAlpha ∨ α = 2)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ((hαmax : α ≤ maxSubcriticalAlpha) →
        ZeroSubcriticalConclusion hf S hS φ D B W L ψ) ∧
      (α = 2 → ZeroOverlapEstimate T f) := by
  constructor
  · intro hαmax
    exact corollary_zero_subcritical hα1 hαmax hf S hS φ D B W L ψ
  · intro hα2
    subst α
    exact corollary_zero_overlap hf

end RieszChaos
