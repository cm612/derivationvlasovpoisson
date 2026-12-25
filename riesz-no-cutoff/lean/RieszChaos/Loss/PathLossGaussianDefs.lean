module

public import RieszChaos.Loss.PathLossFieldDefs
public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.TV
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.WithTop

/-!
# Gaussian path-loss definitions split verbatim from `Loss/PathLoss.lean`

Verbatim split (for the Gaussian branch) of the definitions used in the
frozen statement `theorem_pathloss_gaussian`: `pathReferenceRatio`,
`pathLogReferenceRatio`, `pathVN`, `pathLogMaximum`, `standardNormalCDF`,
`pathLossA`, `pathLossTVLower`, `pathLossPathMaxLower`,
`PathLossFiniteBound`, `PathLossLiminfTV`, `PathLossLiminfPathMax`.
No definition or docstring was changed.  Proof modules import this file and
never `Loss/PathLoss.lean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RieszChaos

/-! ## Pathwise likelihood ratio, `V_N`, and the path maximum -/

/-- The explicit Radon–Nikodym ratio `R_s = (F_s/Q_s)(Z(s))` along the
trajectory `Z(s) = S_s Z(0)` (TeX 2284–2288), with initial law
`G_0 = f_0^{⊗ N}`:
`R_s = ∏_i f_0(Z_0)_i / ∏_i q_s(S_s Z_0)_i`.

The definition is total and depends only on the trajectory point `S_s Z_0`
(since the flow inverse on collision-free configurations gives
`jointDensity S (f 0) s (S_s Z_0) = ∏_i f_0((Z_0)_i)`); it agrees with the
true Radon–Nikodym derivative along collision-free trajectories by
`pathReferenceRatio_eq_densityRatio` and `rnDeriv_particleLaw_referenceLaw`.
At `N = 0` both finite products are `1`, so `R_s = 1`. -/
noncomputable def pathReferenceRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (s : ℝ) (Z0 : Config N) : ℝ :=
  (∏ i : Fin N, f 0 (Z0 i)) /
    (∏ i : Fin N, referenceOneParticleDensity f W N ref s ((S s Z0) i))

/-- `log R_s` along the trajectory started at `Z0`. -/
noncomputable def pathLogReferenceRatio {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (s : ℝ) (Z0 : Config N) : ℝ :=
  Real.log (pathReferenceRatio S f W ref s Z0)

/-- The time-average functional `V_N(t)` of TeX 2286–2288:
`V_N(t) = (1/2) log ((1/t) ∫_0^t R_s^2 ds)`.

The definition is total: on the null collision set it is set to `0`; at
`t = 0` the product `(1/0) * …` is `0` in `ℝ` and `Real.log 0 = 0`; at
`N = 0` the integrand is `1` so `V_N(t) = 0`.  This totalisation differs
from the paper's trajectory definition only on the `G_0`-null collision set
and makes `V_N` measurable from the collision-free continuity lemmas. -/
noncomputable def pathVN {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (t : ℝ) (Z0 : Config N) : ℝ := by
  classical
  exact if Z0 ∈ collisionSet N then 0 else
    (1 / 2 : ℝ) * Real.log
      ((1 / t) * (∫ s in Set.Ioc 0 t,
        (pathReferenceRatio S f W ref s Z0) ^ 2 ∂(volume : Measure ℝ)))

/-- The path maximum `sup_{0 ≤ s ≤ t} log R_s` of TeX 2287, as the literal
order supremum of the image of `[0,t]` on collision-free configurations and
`0` on the collision null set (with Lean's `sSup ∅ = 0` and `sSup` of an
unbounded set as junk values outside the intended domain).  This
totalisation is `G_0`-a.e. the paper's path maximum. -/
noncomputable def pathLogMaximum {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (W : Phase → ℝ) (ref : PathLossReference)
    (t : ℝ) (Z0 : Config N) : ℝ := by
  classical
  exact if Z0 ∈ collisionSet N then 0 else
    sSup ((fun s : ℝ => pathLogReferenceRatio S f W ref s Z0) '' Set.Icc 0 t)

/-! ## Standard normal CDF and the right sides of the liminf bounds -/

/-- The standard normal distribution function `Φ` of TeX 2302–2303. -/
noncomputable def standardNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) x

/-- `A := a √λ` of TeX 2301–2302 (finite `λ`). -/
noncomputable def pathLossA (a lam : ℝ) : ℝ := a * Real.sqrt lam

/-- The right side of the first liminf bound of TeX 2305–2306:
`2 Φ(a√λ) - 1` for finite `λ`, and `1` for `λ = ∞`. -/
noncomputable def pathLossTVLower (a : ℝ) (lam : WithTop ℝ) : ℝ :=
  match lam with
  | ⊤ => 1
  | (lam : ℝ) => 2 * standardNormalCDF (pathLossA a lam) - 1

/-- The right side of the second liminf bound of TeX 2307–2310:
`Φ(A - u/(2A)) - e^u Φ(-A - u/(2A))` with `A = a√λ` for finite `λ`, and
`1` for `λ = ∞`. -/
noncomputable def pathLossPathMaxLower (a : ℝ) (u : ℝ) (lam : WithTop ℝ) : ℝ :=
  match lam with
  | ⊤ => 1
  | (lam : ℝ) =>
      let A := pathLossA a lam
      standardNormalCDF (A - u / (2 * A)) -
        Real.exp u * standardNormalCDF (-A - u / (2 * A))

/-! ## The finite-`λ` and liminf conclusions of `theo:pathloss` -/

/-- The finite-time bound `eq:pathloss` of TeX 2297–2300 for one reference
law: for all `N ≥ 2` and all small positive times `0 < t ≤ tStar`,
`P{V_N(t) < c t log N} ≤ C exp(-(c t log N))`.

The probability is that of the initial product law `G_0 = f_0^{⊗ N}` (under
which `Z(0) ~ G_0` and `Z(s) = S_s Z(0)`); `N = 0, 1` are deliberately outside
the range, as in the theorem. -/
def PathLossFiniteBound (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (c C tStar : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ t : ℝ, 0 < t → t ≤ tStar →
    (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          pathVN (S N) f W ref t Z0 < c * t * Real.log (N : ℝ)} ≤
      C * Real.exp (-(c * t * Real.log (N : ℝ)))

/-- The first liminf lower bound of TeX 2304–2306, uniformly over the two
finite/infinite values of `λ` encoded by `WithTop ℝ`, for one reference law.
The right side is `pathLossTVLower a λ`, equal to the paper's
`2 Φ(a√λ) - 1` for finite `λ > 0` and `1` for `λ = ∞`. -/
def PathLossLiminfTV (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (a γ : ℝ) : Prop :=
  ∀ (tSeq : ℕ → ℝ) (lam : WithTop ℝ), 0 < lam →
    (∀ N : ℕ, 0 < tSeq N) →
    Tendsto tSeq atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 lam) →
    pathLossTVLower a lam ≤
      Filter.liminf (fun N : ℕ =>
        tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
            (referenceLaw f W N ref (tSeq N)) +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              γ * Real.log (N : ℝ) <
                pathVN (S N) f W ref (tSeq N) Z0}) atTop

/-- The second liminf lower bound of TeX 2307–2310, uniformly over
`λ ∈ (0, ∞]`, for one reference law.  The right side is
`pathLossPathMaxLower a u λ`, the paper's normal-tail difference for finite
`λ`, set to `1` at `λ = ∞`. -/
def PathLossLiminfPathMax (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference)
    (S : (N : ℕ) → ℝ → Config N → Config N) (a : ℝ) : Prop :=
  ∀ (tSeq : ℕ → ℝ) (lam : WithTop ℝ), 0 < lam →
    (∀ N : ℕ, 0 < tSeq N) →
    Tendsto tSeq atTop (𝓝 0) →
    Tendsto (fun N : ℕ => ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 lam) →
    ∀ u : ℝ, 0 ≤ u →
      pathLossPathMaxLower a u lam ≤
        Filter.liminf (fun N : ℕ =>
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop

end RieszChaos
