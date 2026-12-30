module

public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupMain
public import RieszChaos.ProofsB.M2FourthPair.Closing
public import RieszChaos.ProofsB.VarSup.ECIdentity
public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import RieszChaos.ProofsB.ECM1OperatorsClosed
public import RieszChaos.ProofsB.E4Disc.TransportBound
public import RieszChaos.ProofsB.E4Free.E4FreeQuadIncrement
public import RieszChaos.ProofsB.EcSCont
public import RieszChaos.ProofsB.EcRTruncMeas
public import RieszChaos.ProofsB.FinalShellClose
public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.Soft.Setup
public import RieszChaos.ProofsB.SoftVlasovFrameCore
public import RieszChaos.Estimates.Backward
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact-Coulomb remainder for Theorem 19 (`theo:soft`, TeX 3354–3396)

This module records the exact-Coulomb subsection of Section 8 of
`Coulomb-subcritical-rev1.tex` (TeX 3354–3396).  In this subsection the
flow, the Vlasov characteristics and the product reference law `G_s` are the
**exact Coulomb** objects associated with the limiting profile `f` of
`SoftSetup`, while a superscript `d` denotes operators built from the
regularised kernel `K^d = regularisedKernel 2 χ d_N` with `d_N = N^{-σ}`,
using that same profile `f` and the same exact Vlasov characteristics.  This
is kept separate from `Soft/TheoremSoft.lean`, where `Λ_{N,t}` and `G_s`
use the regularised profile `f^{d_N}` and the regularised particle flow.

The displayed identity of TeX 3361–3366 is formalised by
`ExactCoulombStoppedRemainderSmall` together with `exactCoulombRHS`, with
first passage of the exact likelihood `Λ_{N,s}` at `γ log N` defined inside
the horizon `[0,T]` by `softFirstPassage`.  The estimates of TeX 3369–3392
are stated separately as explicit OPEN analytic nodes:

* `exactCoulomb_first_integral_bound`: the first integral is bounded by
  `C t` (`‖P_{s,t}^d‖_∞ ≲ d^{-1}`, `‖K-K^d‖_1 ≲ d`, TeX 3369–3371);
* `exactCoulomb_projection_bound`: the two-particle projection kernel of
  `P^d` with `T^a - T^d` and its transpose has second norm
  `O(d √ℓ)` (`a = N^{-2/3}`, TeX 3374–3378);
* `exactCoulomb_softerror_bound_truncated`: the `L²(G_s)` norm of the
  terminal supremum of the **truncated** error `E^trunc` is bounded,
  up to logarithms, by `C(N^{-1/2} d^{-1} a^{-1/2} +
  N^{-1} d^{-3} a^{-1/2})` (TeX 3379–3382);
* `exactCoulomb_softerror_bound_discarded`: the `L¹(G_s)` norm of the
  terminal supremum of the **discarded** error `E^disc = E - E^trunc`
  is bounded, up to logarithms, by `C(a d^{-3} + sqrt N a d^{-1})`
  (TeX 3385–3392).

The main correction relative to the earlier draft is that the exact-flow
transport derivative in `exactCoulombBackwardError` uses the untruncated
Coulomb force and cannot have finite `L²(G_s)` norm (the repeated pair
contains `K(x_i-x_j)` times a velocity gradient of `P^d`).  We therefore
introduce the explicit first-order operator
`exactCoulombTruncatedTransportOperator` (free transport plus the
truncated acceleration built from `K^a = regularisedKernel 2 χ a`,
`a = N^{-2/3}`), define `exactCoulombBackwardErrorTruncated` from it, and
set `E^disc := E - E^trunc`.  In `E^trunc` the quadratic kernel uses
`T^a - T^d` (as in `exactCoulombProjectionKernel`); the remaining
difference `T - T^a` appears only in `E^disc`
(`exactCoulombBackwardDiscardedQuadraticKernel`).

All definitions are total.  Degenerate parameters: `N = 0, 1` have
`ℓ_N = 0`, and `d_0 = 0`; the estimates are asserted eventually
(`∀ᶠ N in atTop`), where `d_N > 0` and `a_N = N^{-2/3} > 0` for `N ≥ 2`.
Existence of the exact Vlasov frame is proved in
`ProofsB/SoftVlasovFrameCore.lean`; the regularised operator/Pkernel data
remain explicit OPEN nodes.  No cited theorem is used as an axiom and no
hypothesis of `ExactCoulombSetup` is an assertion of the paper that is
hidden inside the theorem's conclusion.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal InnerProduct InnerProductSpace

namespace RieszChaos

/-- **OPEN existence node (exact-Coulomb operator data).**  Given the exact
profile and exact Vlasov frame, the regularised operators `T^d`, the
regularised propagator `U^d`, a continuous bounded kernel representative of
`P^d = I-(U^d)^*U^d` with `‖P^d‖_∞ ≲ d^{-1}`, initial-time
differentiability of `P^d` and a uniform `O(d^{-3})` bound on its first
phase derivative (TeX 3383), separate centring/symmetry, and spectral
resolutions of `A_t^d = -P^d_{0,t}` exist on `[0,T0]`.  This is the
regularised backward-data package of TeX 496–505/3357–3371 adapted to the
exact profile and the interval `[0,T0]`; it is not proved here. -/
theorem exists_exactCoulombOperators {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    Nonempty (ExactCoulombOperators T0 f χ σ Φ) :=
  RieszChaos.exists_exactCoulombOperators_proof hb hΦ

/-- **Analytic node (exact-Coulomb identity, TeX 3356–3366).**  For
every fixed horizon `T ∈ (0,T0]` (in particular the `T` of `theorem_soft`),
there is `γ > 0` such that, uniformly up to the first passage of the exact
likelihood `Λ_{N,s}` at `γ log N`,
`Λ_{N,t} = B_N(A_t^d)(Z(0)) + m(A_t^d)
 + ∫_0^t ⟨P_{s,t}^d, T_s - T_s^d⟩ ds
 - ∫_0^t B_N(b_s - b_s^d)(Z(s)) ds + o_P(1)`.
The `o_P(1)` is formalised by `ExactCoulombStoppedRemainderSmall`. -/
theorem exactCoulomb_identity {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ := by
  exact ProofsB.varSup_ec_identity D hTpos hT
    (ProofsB.E4Inc.exactCoulombTruncatedIncrementBound_proved D hTpos hT)
    (ProofsB.E4Disc.exactCoulombDiscNonPairingBound_proved D hTpos hT)
    (exactCoulombTruncatedQuadraticSupBound_proved D hTpos hT)
    (ProofsB.exactCoulombDiscardedQuadraticSupBound_proved D hTpos hT)

/-- **OPEN analytic node (first integral bound, TeX 3369–3371).**  The first
integral in the exact-Coulomb identity is bounded by `C t`, uniformly in
`N ≥ 1` and `t ∈ [0,T]`, using `‖P_{s,t}^d‖_∞ ≲ d^{-1}` and
`‖K - K^d‖_1 ≲ d`. -/
theorem exactCoulomb_first_integral_bound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      |exactCoulombFirstIntegral D N t| ≤ C * t :=
  ProofsB.exactCoulomb_first_integral_bound_proof D hTpos hT

/-- **OPEN analytic node (two-particle projection error, TeX 3374–3378).**
The two-particle projection of the triple sum changes by a product of
`P^d` with `T^a - T^d` and its transpose whose second norm is `O(d √ℓ)`,
uniformly in `s,t ∈ [0,T]` and eventually in `N`. -/
theorem exactCoulomb_projection_bound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f 0)
            (exactCoulombProjectionKernel D N s t)) ≤
          C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) :=
  ProofsB.exactCoulomb_projection_bound_of_setup_closed D hTpos hT

/-- **OPEN analytic node (truncated `eq:softerror` bound, TeX 3379–3382).**
For fixed `T ∈ (0,T0]`, the `L²(G_s)` norms (`G_s = productLaw f s N`) of
the terminal suprema of the truncated exact-Coulomb backward error
`E^trunc` are eventually bounded, uniformly in `s ∈ [0,T]`, by
`C (1 + log N)^k (N^{-1/2} d^{-1} a^{-1/2} + N^{-1} d^{-3} a^{-1/2})`
with `d = N^{-σ}` and `a = N^{-2/3}`.  This replaces the false bound for
the untruncated exact-flow error. -/
theorem exactCoulomb_softerror_bound_truncated {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        exactCoulombBackwardErrorTruncatedL2 D T N s ≤
          ENNReal.ofReal (C * exactCoulombErrorFactorLog σ N k) := by
  exact ProofsB.exactCoulomb_softerror_bound_truncated_of_inputs D hTpos hT
    (ProofsB.exactCoulombTruncatedSelfZero_proof D hTpos hT)
    (ProofsB.EcS.ecs_hCont D hTpos hT)
    (ProofsB.ecr_truncatedMeasurable_proof D hTpos hT)
    (ProofsB.E4Inc.exactCoulombTruncatedIncrementBound_proved D hTpos hT)

/-- **OPEN analytic node (discarded-force bound, TeX 3385–3392).** For
fixed `T ∈ (0,T0]`, the `L¹(G_s)` norms (`G_s = productLaw f s N`) of the
terminal suprema of the discarded exact-Coulomb backward error
`E^disc = E - E^trunc` are eventually bounded, uniformly in `s ∈ [0,T]`,
by `C (1 + log N)^k (a d^{-3} + sqrt N · a d^{-1})` with `d = N^{-σ}` and
`a = N^{-2/3}`. -/
theorem exactCoulomb_softerror_bound_discarded {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        exactCoulombBackwardErrorDiscL1 D T N s ≤
          ENNReal.ofReal (C * exactCoulombDiscardFactorLog σ N k) := by
  exact ProofsB.exactCoulomb_softerror_bound_discarded_of_nonpairing D hTpos hT
    (ProofsB.E4Disc.exactCoulombDiscNonPairingBound_proved D hTpos hT)

end RieszChaos
