module

public import VPFPChaos.Setting.Particles
public import VPFPChaos.Setting.Limit
public import VPFPChaos.Setting.Forward
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-!
# The main statement (theorem `theo:main`, paper `VPFP-rev1.tex` L111-140)

`VPFPMainStatement` is the conjunction of five named parts, each with a docstring quoting the
TeX lines it formalises. Every part is a `def : Prop`, and the quantifiers follow the paper:
* `T`, `C` depend on the interaction `I` (which contains `geom, c, σ, ε`) and on the data
  parameters `α, M_α, ‖f_in‖_∞` (bound `Λ`), and not on `f_in` within the class (L117-121);
* the solution `f` (with field `E`) and the Wiener measure `W` are universally quantified inside
  each part. The one-particle law `P` is built from the solution `f` (C7) and from `W` (C3).

Readings (deviations from the paper are listed in the report and in the docstrings):
* `P_N`, `P_N^{(k)}`, `P^{⊗k}`: laws on `(C([0,T], Phase) ⊔ {†})^N` and its marginals. The
  one-particle law `P` on `C` is embedded into `CemPath T` by `Sum.inl` (`onePathLawCem`).
* Entropy: `H(μ_N | f_in^{⊗N})` is `klDiv`, and the hypothesis `sup_N H < ∞` is
  `(⨆ N, klDiv …) ≠ ⊤` (C5). The distance `‖·‖_TV` is `tvDist`.
* `o(N^{8/25})`: `(k N : ℝ) =o[atTop] (N : ℝ) ^ (8/25)`.
* Uniform in `t`: `∀ᶠ N, ∀ t ∈ [0,T], …` (C9).
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Asymptotics
open scoped NNReal ENNReal

/-- The one-particle law `P` viewed on the path space `CemPath T`, so that it can be compared
with `P_N^{(k)}`, which lives on `(C ⊔ {†})^k`. -/
noncomputable def onePathLawCem (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ)
    (E : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos)) : Measure (CemPath T) :=
  (onePathLaw I T fIn E W).map Sum.inl

/-- The entropy hypothesis of the paper (L127-128, `sup_N H(μ_N | f_in^{⊗N}) < ∞`), in the form
`(⨆ N, klDiv …) ≠ ⊤` (decision C5). The default `klDiv = ∞` for `μ_N ≪̸ f_in^{⊗N}` makes the
hypothesis false, so it is never satisfied by default. -/
def HasBoundedEntropy (fIn : Phase → ℝ) (μ : ∀ N : ℕ, Measure (Config N)) : Prop :=
  (⨆ N : ℕ, InformationTheory.klDiv (μ N) (Measure.pi fun _ : Fin N => initialMeasure fIn)) ≠ ⊤

/-- The empirical functional of the paths: `(1/N) ∑_i φ(ω_i)`, with `φ` extended by `0` on the
cemetery `†` (the paper's empirical measure is a measure on `C ⊔ {†}`, and `†` is never tested). -/
noncomputable def empiricalPairing (T : ℝ≥0) (N : ℕ) (φ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → ℝ)
    (ω : Fin N → CemPath T) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Sum.elim φ (fun _ => 0) (ω i)

/-- **Part (a): the limiting equation.** TeX L111-113 and L117-121 (the statement of
`theo:main`): "there exist $T>0$ and $C>0$ depending only on $\mathcal X,c,\sigma,\alpha,M_\alpha,\|f_{in}\|_\infty$
and computable from the proof, such that \eqref{eq:pde} has a unique probability solution with
bounded field on $[0,T]$". The one-particle law of L99-100 ("denote by $P$ the law on
$C([0,T],\Omega)$ of one particle with initial density $f_{in}$ and force $E_t(X)$") is made
well-defined by the last two clauses (C7).

Formalised as: existence of a probability solution with bounded field; uniqueness on `[0,T]`
(`f t = f' t`, C6); for every solution, the canonical field `E_t(x) = ∫ K(x-y) ρ_t(dy)` is jointly
continuous on `[0,T] × ℝ³`, the integral converges absolutely for every `x` and `t ∈ [0,T]`, and
it is bounded; for every start point and every noise path with `w 0 = 0` (almost every path for `W`;
for `w 0 ≠ 0` the equation at time `0` contradicts the start), the one-particle equation has a unique
solution on `[0,T]`. -/
def LimitEquationPart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  (∃ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E) ∧
  (∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos) (f' : ℝ → Measure Phase) (E' : ℝ → Pos → Pos),
    IsProbSolution I T fIn f E → IsProbSolution I T fIn f' E' →
      ∀ t ∈ Set.Icc (0 : ℝ) T, f t = f' t) ∧
  (∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
    ContinuousOn (fun p : ℝ × Pos => canonicalField I f p.1 p.2)
        (Set.Icc (0 : ℝ) T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos,
        Integrable (fun y => I.K (x - y)) (marginalX (f t))) ∧
    (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖canonicalField I f t x‖ ≤ M) ∧
    (∀ (z0 : Phase) (w : C(ℝ≥0, Pos)), w 0 = 0 → ∃ γ : ℝ → Phase,
      IsOneParticleSol I (canonicalField I f) T z0 w γ ∧
        ∀ γ' : ℝ → Phase, IsOneParticleSol I (canonicalField I f) T z0 w γ' →
          ∀ t ∈ Set.Icc (0 : ℝ) T, γ' t = γ t))

/-- **Part (b): i.i.d. data.** TeX L121-126 (the claim `eq:claim`): "For $\mu_N=f_{in}^{\otimes N}$ we
have
$\forall\,N\ge3,\ 1\le k\le N$, $\PP(\xi_N\le T)\le\frac C{\log N}$,
$\|P_N^{(k)}-P^{\otimes k}\|_{\TV}\le C\left(\frac1{\log N}+\sqrt k\,N^{-4/25}\right)$."

`P(ξ_N ≤ T)` is the mass of the event that all `N` paths are `†`, which is `ξ_N ≤ T` for `N ≥ 1`
(`pathMap_allCem_iff`). The statement holds for every solution `f` of eq:pde with bounded field and
every Wiener measure `W` (C3). -/
def IIDBoundPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ (N : ℕ), 3 ≤ N → ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
    particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
        {ω | ∀ i : Fin N, ω i = Sum.inr ()} ≤ ENNReal.ofReal (C / Real.log N) ∧
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W)
      ≤ C * (1 / Real.log N + Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)))

/-- **Part (c), first half: the entropy case.** TeX L127-134: "For any symmetric initial laws
$\mu_N$ satisfying \eqref{eq:entr}, $\PP(\xi_N\le T)$ tends to zero and $P_N^{(k)}$ converges to
$P^{\otimes k}$ in total variation for $k=o(N^{8/25})$", where \eqref{eq:entr} is
$\sup_N H(\mu_N\mid f_{in}^{\otimes N})<\infty$.

The initial laws are probability measures (`μ_N` are initial laws; without this, a mass-`2`
multiple of `f_in^{⊗N}` has finite entropy and the total variation statement would be false). For
all symmetric probability `μ_N` with `HasBoundedEntropy fIn μ`:
`P(ξ_N ≤ T) → 0`, and for every `k = k(N)` with `k N ≤ N` and `k = o(N^{8/25})`,
`‖P_N^{(k)} - P^{⊗k}‖_TV → 0`. The lower bound `1 ≤ k N` is not imposed: it would contradict
`k N ≤ N` at `N = 0`, and `k = 0` is harmless (both marginals live on the one-point space
`Fin 0 → …`, so the total variation is `0`). -/
def EntropyCasePart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
    Tendsto (fun N : ℕ => particleLaw I T (μ N) W {ω | ∀ i : Fin N, ω i = Sum.inr ()})
        atTop (𝓝 0) ∧
    ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
      (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) →
      Tendsto (fun N : ℕ => tvDist (firstMarginal (hk N) (particleLaw I T (μ N) W))
          (Measure.pi fun _ : Fin (k N) => onePathLawCem I T fIn (canonicalField I f) W))
        atTop (𝓝 0)

/-- **Part (c), second half: empirical measures.** TeX L133-134: "The empirical measure of the paths
converges weakly in probability to $P$."

For every bounded continuous `φ` on `C([0,T], Phase)` and every `ε > 0`,
`P_N(|⟨L_N, φ⟩ - P(φ)| > ε) → 0`, where `L_N` is the empirical measure of the `N` paths. The
cemetery `†` is never tested (`empiricalPairing`). -/
def EmpiricalPart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
  ∀ φ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → ℝ, Continuous φ → (∃ M : ℝ, ∀ ω, |φ ω| ≤ M) →
  ∀ ε > 0,
    Tendsto (fun N : ℕ => particleLaw I T (μ N) W
        {ω | ε < |empiricalPairing T N φ ω
          - ∫ ω', φ ω' ∂(onePathLaw I T fIn (canonicalField I f) W)|})
      atTop (𝓝 0)

/-- **Part (d): the forward equation.** TeX L135-137: "For any probability solution of the forward
equation associated with \eqref{eq:sde} with these initial laws, even if the equation is only
imposed on $\mathcal O$, the $k$-particle marginal converges to $f_t^{\otimes k}$ in total
variation uniformly on $[0,T]$ in the same range of $k$."

For every family of probability solutions `ν_N` of the forward equation (`IsForwardSol`, C9) with
initial laws `μ_N` as in part (c), for every `k = k(N)` with `k N ≤ N` and `k = o(N^{8/25})` (no lower bound `1 ≤ k N`, see
part (c): it would contradict `k N ≤ N` at `N = 0`; `k = 0` is trivial), and
every `ε > 0`: for all large `N`, `sup_{t ∈ [0,T]} ‖ν_{N,t}^{(k)} - f_t^{⊗k}‖_TV ≤ ε`. -/
def ForwardPart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
  ∀ ν : ∀ N : ℕ, ℝ → Measure (Config N), (∀ N : ℕ, IsForwardSol I T (μ N) (ν N)) →
  ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) →
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      tvDist (firstMarginal (hk N) (ν N t)) (Measure.pi fun _ : Fin (k N) => f t) ≤ ε

/-- **The main theorem** (`theo:main`, TeX L111-140). For every interaction `I` (geometry, `c`, `σ`,
sign `ε`) and data parameters `α > 0`, `M_α`, `Λ` (the bound `‖f_in‖_∞`), there are `T > 0` and
`C > 0`, chosen before the initial density, such that for every `f_in` in the class
`IsInitialDensity` all five parts hold: (a) the limiting equation, (b) the i.i.d. bound, (c) the
entropy case, (c') the empirical measures, (d) the forward equation. -/
def VPFPMainStatement : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 < C ∧
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
        LimitEquationPart I T fIn ∧ IIDBoundPart I T C fIn ∧ EntropyCasePart I T fIn ∧
          EmpiricalPart I T fIn ∧ ForwardPart I T fIn

end VPFPChaos
