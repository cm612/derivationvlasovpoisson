module

public import RieszChaos.Loss.PathLossGaussianSupport
public import RieszChaos.ProofsB.MixtureClosing
public import RieszChaos.ProofsB.BackwardTerminal
public import RieszChaos.Proofs.GaussianMGF
public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.ProofsB.Target1Proof
public import RieszChaos.ProofsB.Target2Closing
public import RieszChaos.Loss.PathLossBackwardDefs
public import RieszChaos.Loss.PathLossFieldDefs
public import RieszChaos.Setting.Prelude
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.TV
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.WithTop

/-!
# Pathwise loss of control (`theo:pathloss`)

This module states the path-loss theorem of `Coulomb-subcritical-rev1.tex`,
TeX 2274–2313 and 2360–2469, together with the measure-theoretic,
Radon–Nikodym and path-supremum interfaces used in its proof.

* The two reference laws `Q_s` of TeX 2277–2282 are separated:
  `Q_s = G_s = f_s^{⊗N}` (`PathLossReference.gaussian`) and
  `Q_s = ((1 - N⁻¹) f_s + N⁻¹ W)^{⊗N}` (`PathLossReference.mixture`).
* `pathReferenceRatio` is the explicit ratio `R_s = (F_s/Q_s)(Z(s))` along the
  collision-free Newton trajectories of TeX 2284–2288, with initial law
  `G_0 = f_0^{⊗N}`; `pathVN` is `V_N(t)` and `pathLogMaximum` is
  `sup_{0 ≤ s ≤ t} log R_s`.
* `pathLossTVLower` and `pathLossPathMaxLower` are the two right sides of the
  liminf bounds of TeX 2304–2312, extended by `1` at `λ = ∞` (encoded by
  `WithTop ℝ`, with no `EReal` arithmetic).
* The analytic inputs of the paper's proof are separated as explicit open
  nodes: `gaussian_quadratic_mgf_bound` records the Gaussian tail bound of
  TeX 2383–2386, and `theorem_pathloss_gaussian` /
  `theorem_pathloss_mixture` are the full headline statements (the
  replacement argument `eq:quadraticloss` and the triangular CLT are
  internal to these open analytic nodes).  `theorem_pathloss` packages both
  reference-law cases, and `pathLoss_infiniteLambda_*` record the `λ = ∞`
  specialization with right sides equal to `1`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RieszChaos

/-! ## The finite-`λ` and liminf conclusions of `theo:pathloss` -/

/-- **Open headline node B12 (Gaussian reference law).**
Theorem 12 (`theo:pathloss`) of `Coulomb-subcritical-rev1.tex`,
TeX 2294–2313, for the reference law `Q_s = G_s = f_s^{⊗ N}`.

The constants `a, c, C, γ, t_*` are positive and depend only on the profile
`PathLossProfile T f` (TeX 2274–2276: positivity, bounded Lipschitz
field/score, and rapid uniform decay of `f_s` through derivative order 2; no
all-order Schwartz hypothesis; `BaseProfile.toPathLossProfile` shows that
`BaseProfile` is a special case).  They are chosen before the flow family
`S`.  The condition
`t_* ≤ T` is harmless (the existence assertion is unchanged by replacing
`t_*` with `min t_* T`, since `T > 0`).  The finite-time bound is
`PathLossFiniteBound`, and both liminf lower bounds are
`PathLossLiminfTV` and `PathLossLiminfPathMax`, with the right sides extended
to `1` at `λ = ∞`.  The analytic proof (quadratic-form Gaussian tails,
replacement argument, triangular CLT) is deferred to Phase 3; no paper-proved
hypothesis is added as a headline assumption. -/
theorem theorem_pathloss_gaussian {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a := by
  exact theorem_pathloss_gaussian_closed_gen hbase

/-- **Open headline node B12 (mixture reference law).**
Theorem 12 (`theo:pathloss`) of `Coulomb-subcritical-rev1.tex`,
TeX 2294–2313, for the mixture reference law
`Q_s = ((1 - N⁻¹) f_s + N⁻¹ W)^{⊗ N}` of TeX 2279–2281.

For every marginal bound `M > 0`, the constants `a, c, C, γ, t_*` are chosen
before `W` and depend only on the profile `PathLossProfile T f` (finite-order
C² rapid decay, TeX 2274–2276; `BaseProfile` is a special case) and on
`M`; `W`
enters only through `IsReferenceMixtureDensity W M` (continuous probability
density with spatial marginal bounded by `M`).  The condition `t_* ≤ T` is
again harmless. -/
theorem theorem_pathloss_mixture {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a := by
  exact theorem_pathloss_mixture_closed hbase


/-- `theorem_pathloss` packages the two reference-law cases of
Theorem 12 (`theo:pathloss`, TeX 2294–2313); it is the planned headline
declaration of `Loss/PathLoss.lean`.  It is a direct consequence of the two
explicit open nodes `theorem_pathloss_gaussian` and
`theorem_pathloss_mixture` and carries the same `sorryAx` until Phase 3. -/
theorem theorem_pathloss {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    (∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a) ∧
    (∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a) :=
  ⟨theorem_pathloss_gaussian hbase, theorem_pathloss_mixture hbase⟩

/-- The infinite-`λ` case of the first and second liminf bounds for the
Gaussian reference law: when `t_N → 0` and `t_N log N → ∞`, both right sides
of TeX 2304–2312 are equal to `1`. -/
theorem pathLoss_infiniteLambda_gaussian {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
        ∀ (tSeq : ℕ → ℝ), (∀ N : ℕ, 0 < tSeq N) →
          Tendsto tSeq atTop (𝓝 0) →
          Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop atTop →
          (1 ≤ Filter.liminf (fun N : ℕ =>
              tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
                  (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)) +
                (initialProductLaw (f 0) N).real
                  {Z0 : Config N |
                    γ * Real.log (N : ℝ) <
                      pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop) ∧
          (∀ u : ℝ, 0 ≤ u →
            1 ≤ Filter.liminf (fun N : ℕ =>
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  u < pathLogMaximum (S N) f (fun _ => 0) .gaussian
                    (tSeq N) Z0}) atTop) := by
  obtain ⟨a, c, C, γ, tStar, ha, hc, hC, hγ, htStar, htT, h⟩ :=
    theorem_pathloss_gaussian hbase
  refine ⟨a, c, C, γ, tStar, ha, hc, hC, hγ, htStar, htT, ?_⟩
  intro S hS tSeq htpos ht0 htinf
  have hcoe : Tendsto (fun N : ℕ =>
      ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 (⊤ : WithTop ℝ)) :=
    (WithTop.tendsto_coe_atTop (ι := ℝ)).comp htinf
  have htop : (0 : WithTop ℝ) < ⊤ := by simp
  have hlim := h S hS
  constructor
  · have hTV := hlim.2.1 tSeq ⊤ htop htpos ht0 hcoe
    simpa using hTV
  · intro u hu
    have hmax := hlim.2.2 tSeq ⊤ htop htpos ht0 hcoe u hu
    simpa using hmax

/-- The infinite-`λ` case of the two liminf bounds for the mixture reference
law. -/
theorem pathLoss_infiniteLambda_mixture {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
            ∀ (tSeq : ℕ → ℝ), (∀ N : ℕ, 0 < tSeq N) →
              Tendsto tSeq atTop (𝓝 0) →
              Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop atTop →
              (1 ≤ Filter.liminf (fun N : ℕ =>
                  tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
                      (referenceLaw f W N .mixture (tSeq N)) +
                    (initialProductLaw (f 0) N).real
                      {Z0 : Config N |
                        γ * Real.log (N : ℝ) <
                          pathVN (S N) f W .mixture (tSeq N) Z0}) atTop) ∧
              (∀ u : ℝ, 0 ≤ u →
                1 ≤ Filter.liminf (fun N : ℕ =>
                  (initialProductLaw (f 0) N).real
                    {Z0 : Config N |
                      u < pathLogMaximum (S N) f W .mixture (tSeq N) Z0}) atTop) := by
  intro M hM
  obtain ⟨a, c, C, γ, tStar, ha, hc, hC, hγ, htStar, htT, h⟩ :=
    theorem_pathloss_mixture hbase M hM
  refine ⟨a, c, C, γ, tStar, ha, hc, hC, hγ, htStar, htT, ?_⟩
  intro W hW S hS tSeq htpos ht0 htinf
  have hcoe : Tendsto (fun N : ℕ =>
      ((tSeq N * Real.log (N : ℝ) : ℝ) : WithTop ℝ))
      atTop (𝓝 (⊤ : WithTop ℝ)) :=
    (WithTop.tendsto_coe_atTop (ι := ℝ)).comp htinf
  have htop : (0 : WithTop ℝ) < ⊤ := by simp
  have hlim := h W hW S hS
  constructor
  · have hTV := hlim.2.1 tSeq ⊤ htop htpos ht0 hcoe
    simpa using hTV
  · intro u hu
    have hmax := hlim.2.2 tSeq ⊤ htop htpos ht0 hcoe u hu
    simpa using hmax


/-! ## Gaussian quadratic-tail interface (TeX 2383–2386) -/

/-- **Open analytic interface (Gaussian quadratic exponential moment).**
For a standard normal variable `ξ`, the bound
`E exp(b (ξ² - 1)) ≤ exp(2 b²)` for `|b| ≤ 1/4` is the Gaussian tail input
used at TeX 2383–2386 in the proof of `eq:quadraticloss`.  The explicit
constant `2` is valid (the exact moment is `exp(-b) (1 - 2b)^{-1/2}` for
`b < 1/2`, and `-b - (1/2) log (1 - 2b) ≤ 2 b²` for `|b| ≤ 1/4`). -/
theorem gaussian_quadratic_mgf_bound (b : ℝ) (hb : |b| ≤ 1 / 4) :
    (∫ x : ℝ, Real.exp (b * (x ^ 2 - 1)) ∂(gaussianReal 0 1)) ≤
      Real.exp (2 * b ^ 2) :=
  Proofs.gaussian_quadratic_mgf_bound_proof b hb

/-! ## Field estimates `eq:field` and its truncated `p = 3/2` version -/

/- The backward-test definitions and their zero witnesses are in
`Loss/PathLossBackwardDefs.lean`, so proof modules need not import this file. -/

/-- **Open existence node for backward terminal values.**  A terminal `C_b^1`
test can be propagated by `∂_t a_t = T_t^* a_t`, with a uniform constant
multiple of its terminal bound. -/
theorem exists_backwardTest_terminal {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
        ∀ t₀ ∈ profileTimeInterval T,
          ∃ a : ℝ → Phase → ℝ,
            IsBackwardTest 2 T f Φ a ∧ a t₀ = φ ∧
            ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) (C * A) :=
  ProofsB.exists_backwardTest_terminal_closed hbase hframe


/-- **Open analytic interface: `eq:field` for `4/3 < p < 3/2`.**
This is the displayed estimate of TeX 655–659:
for all `4/3 < p < 3/2`, the normalized empirical field transport
derivative has `L^p(G_s)` norm bounded by
`C_p N^{2/p - 3/2} ‖a_s‖_{C_b^1}` (with a pointwise `C_b^1` bound `A` on
`a_s` and the backward equation `∂_t a_t = T_t^* a_t` of TeX 647;
integrability of `|D_N X|^p` is part of the conclusion, not an extra
hypothesis).  The constant depends only on `p`, the profile and the
Vlasov frame, and is chosen before `N`, the Newton flow, `s` and the test. -/
theorem pathLoss_eq_field {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ) :
    (∀ p : ℝ, 4 / 3 < p → p < 3 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (a : ℝ → Phase → ℝ), IsBackwardTest 2 T f Φ a →
          ∀ (A : ℝ), IsCbOneBound (a s) A →
          (Integrable (fun Z : Config N =>
              |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p)
            (productLaw f s N)) ∧
          configLpNorm (productLaw f s N) p
              (fun Z : Config N =>
                pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z)
            ≤ C * (N : ℝ) ^ (2 / p - 3 / 2) * A) :=
  pathLoss_eq_field_m6 hbase hframe

/-- **Open analytic interface: truncated `eq:field` at `p = 3/2`.**
This is the displayed estimate of TeX 2414–2418:
`‖1_{min_{i≠j}|x_i-x_j| ≥ N^{-3}} D_N X_{N,s}(a_s)‖_{L^{3/2}(Q_s)}
 ≲ m^4 N^{-1/6} (log N)^{2/3}` under `‖a_s‖_{C_b^1} ≲ m^4` and the same
backward-test equation, for either reference law `Q_s` (`ref = .gaussian`
or `.mixture` with `IsReferenceMixtureDensity W M`).  Integrability of the
`3/2`-power is part of the conclusion. -/
theorem pathLoss_eq_field_truncated_p32 {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ref : PathLossReference) (W : Phase → ℝ),
        (ref = .mixture → IsReferenceMixtureDensity W M) →
        ∀ (N : ℕ), 2 ≤ N →
      ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
      ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ a : ℝ → Phase → ℝ, IsBackwardTest 2 T f Φ a →
        ∀ m : ℕ, 1 ≤ m →
        IsCbOneBound (a s) ((m : ℝ) ^ 4) →
          (Integrable (fun Z : Config N =>
              |pathLossTruncatedTransportField T S Φ a m s Z| ^ (3 / 2 : ℝ))
            (referenceLaw f W N ref s)) ∧
          configLpNorm (referenceLaw f W N ref s) (3 / 2 : ℝ)
              (fun Z : Config N =>
                pathLossTruncatedTransportField T S Φ a m s Z)
            ≤ C * (m : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
  ProofsB.pathLoss_eq_field_truncated_p32_closed hbase hframe

end RieszChaos
