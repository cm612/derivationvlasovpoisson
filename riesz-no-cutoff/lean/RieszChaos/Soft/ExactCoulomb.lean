module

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

/-! ## Base setup and exact objects -/

/-- The base hypotheses of TeX 3354–3396: the regularised cutoff setup of
`SoftSetup`, with the stronger exponent restriction `0 < σ < 1/6` and the
exact limiting Coulomb profile `f` (no regularised profile family is used in
this subsection). -/
structure ExactCoulombBase (σ T0 : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hσ0 : 0 < σ
  hσ : σ < 1 / 6
  hT0 : 0 < T0
  cutoff : SmoothCutoff χ
  limiting : SoftProfileCoulomb T0 f

/-- Every `SoftSetup` with the additional condition `σ < 1/6` restricts to
the exact-Coulomb base setup. -/
theorem ExactCoulombBase.ofSoftSetup {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (hσ6 : σ < 1 / 6) :
    ExactCoulombBase σ T0 χ f where
  hσ0 := h.hσ0
  hσ := hσ6
  hT0 := h.hT0
  cutoff := h.cutoff
  limiting := h.limiting.toSoftProfileCoulomb

/-- The one-particle `L²` space `L²(f_0 dz)` of the exact profile. -/
abbrev ExactCoulombSpace (f : ℝ → Phase → ℝ) : Type :=
  Lp ℝ 2 (vlasovMeasure f 0)

/-- Exact Coulomb Vlasov characteristics on `[0,T0]` (the exact-profile
characteristic family `Φ_{t,s}` of `eq:vlasov` with `α = 2`).  This is the
`softTimeInterval` analogue of `IsVlasovFrame` of
`RieszChaos.Setting.Linearised`, used here for the exact profile `f`. -/
structure IsSoftVlasovFrameOn (T0 : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  identity : ∀ s ∈ softTimeInterval T0, ∀ z : Phase, Φ s s z = z
  composition : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0,
    ∀ r ∈ softTimeInterval T0, ∀ z : Phase, Φ t s (Φ s r z) = Φ t r z
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ p.1 0 p.2)
    ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase))
  contDiffOn_backward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
    ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase))
  deriv : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
    HasDerivWithinAt (fun r : ℝ => Φ r s z)
      (vlasovField 2 f t (Φ t s z)) (softTimeInterval T0) t
  pushes_measure : ∀ t ∈ softTimeInterval T0,
    MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t)
  pushes_measure_backward : ∀ t ∈ softTimeInterval T0,
    MeasurePreserving (Φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0)

/-- **Existence of exact Vlasov characteristics on `[0,T0]`.**
Under the smooth positive exact profile assumptions, the characteristic flow
of the exact Coulomb Vlasov equation exists on the common interval
`[0,T0]` with the properties of `IsSoftVlasovFrameOn`. -/
theorem exists_softVlasovFrame {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsSoftVlasovFrameOn T0 f Φ := by
  obtain ⟨Φ, h⟩ := ProofsB.softVlasovFrame_fields hb.limiting hb.hT0
  exact ⟨Φ,
    { identity := h.identity
      composition := h.composition
      contDiffOn := h.contDiffOn
      contDiffOn_backward := h.contDiffOn_backward
      deriv := h.deriv
      pushes_measure := h.pushes_measure
      pushes_measure_backward := h.pushes_measure_backward }⟩

/-- The exact-Coulomb operator data.  `T` is represented by the exact
pulled-back kernel `pulledBackKernel 2 f Φ`, while `Td` is represented by
the regularised pulled-back kernel `regularisedPulledBackKernel 2 χ d_N f Φ`
built with the **same** exact profile `f` and exact characteristics `Φ`;
`Ud` is the regularised propagator solving the linearised equation with
generator `Td`, and `Pkernel` is a continuous bounded representative of
`P_{s,t}^d = I - (U_{t,s}^d)^* U_{t,s}^d`. -/
structure ExactCoulombOperators (T0 : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (σ : ℝ) (Φ : ℝ → ℝ → Phase → Phase) where
  T : ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f)
  T_rep : ∀ t ∈ softTimeInterval T0,
    RepresentsIntegralOperator (pulledBackKernel 2 f Φ t) (T t)
  Td : (N : ℕ) → ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f)
  Td_rep : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0,
    RepresentsIntegralOperator
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ t) (Td N t)
  Ud : (N : ℕ) → ℝ → ℝ →
    (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f)
  Ud_prop : ∀ N : ℕ, IsLinearisedPropagator (softTimeInterval T0)
    (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ) (Td N) (Ud N)
  Pkernel : (N : ℕ) → ℝ → ℝ → Phase → Phase → ℝ
  Pkernel_joint_continuous : ∀ N : ℕ, ContinuousOn
    (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      Pkernel N p.1.1 p.1.2 p.2.1 p.2.2)
    (((softTimeInterval T0 ×ˢ softTimeInterval T0)) ×ˢ
      (Set.univ : Set (Phase × Phase)))
  Pkernel_phase_contDiff : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
    ∀ t ∈ softTimeInterval T0,
      ContDiff ℝ 1 (fun p : Phase × Phase => Pkernel N s t p.1 p.2)
  Pkernel_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      ∀ z z' : Phase, |Pkernel N s t z z'| ≤ C / softCutoffScale σ N
  /-- Differentiability in the initial time variable, not merely an `fderiv`
  junk value at nondifferentiable points (needed by the explicit truncated
  first-order operator). -/
  Pkernel_differentiable_s : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
    ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      DifferentiableWithinAt ℝ (fun r : ℝ => Pkernel N r t z z')
        (softTimeInterval T0) s
  /-- Uniform-in-`N` `O(d^{-3})` bound on the first phase derivative of
  `Pkernel` (TeX 3383). -/
  Pkernel_phase_deriv_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      ∀ z z' : Phase,
        ‖fderiv ℝ (fun p : Phase × Phase => Pkernel N s t p.1 p.2) (z, z')‖ ≤
          C / (softCutoffScale σ N) ^ 3
  Pkernel_symmetric : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
    ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      Pkernel N s t z z' = Pkernel N s t z' z
  Pkernel_centred : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
    ∀ t ∈ softTimeInterval T0,
      IsSeparatelyCentredKernel (vlasovMeasure f 0) (Pkernel N s t)
  Pkernel_rep : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
    ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (Pkernel N s t) (P_R (Ud N) s t)
  spectral_A : ∀ N : ℕ, ∀ t ∈ softTimeInterval T0,
    HasSpectralResolution (A_t_R (Ud N) t)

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
    Nonempty (ExactCoulombOperators T0 f χ σ Φ) := by
  sorry

/-- Full exact-Coulomb comparison data: base setup, exact Coulomb particle
flow `S_N` (`IsRieszParticleFlow 2`), exact Vlasov frame `Φ`, and the
regularised operator family.  The exact flow is used in `Λ_{N,t}` and in
`G_s = f_s^{⊗N}`; superscript-`d` operators use the regularised kernel with
the same profile `f`. -/
structure ExactCoulombSetup (σ T0 : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) where
  base : ExactCoulombBase σ T0 χ f
  S : (N : ℕ) → ℝ → Config N → Config N
  flow : ∀ N : ℕ, IsRieszParticleFlow 2 (S N)
  Φ : ℝ → ℝ → Phase → Phase
  frame : IsSoftVlasovFrameOn T0 f Φ
  ops : ExactCoulombOperators T0 f χ σ Φ

/-! ## Exact likelihood, first passage and the exact-Coulomb RHS -/

/-- The exact Coulomb path log-likelihood `Λ_{N,t}` of TeX 97–100 evaluated
along the exact Coulomb flow `S_N` and exact profile `f`. -/
noncomputable def exactCoulombLambda {N : ℕ}
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ)
    (t : ℝ) (Z : Config N) : ℝ :=
  pathLogRatio S f (f 0) t Z

/-- The truncation scale `a := N^{-2/3}` of TeX 3375 (total in `N`, with
Lean convention `a_0 = 0`). -/
noncomputable def exactTruncationScale (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(2 / 3 : ℝ))

/-- The first integral of the exact-Coulomb identity (TeX 3364):
`∫_0^t ⟨P_{s,t}^d, T_s - T_s^d⟩ ds`, where the pairing is the
kernel pairing with respect to the initial measure `f_0 dz`. -/
noncomputable def exactCoulombFirstIntegral {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
      (fun z z' : Phase =>
        pulledBackKernel 2 f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z')

/-- The second integral of the exact-Coulomb identity (TeX 3365):
`-∫_0^t B_N(b_s - b_s^d)(Z(s)) ds` along the exact flow. -/
noncomputable def exactCoulombSecondIntegral {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (t : ℝ) (Z : Config N) : ℝ :=
  ∫ s in (0 : ℝ)..t,
    pairKernelAverage
      (fun z z' : Phase =>
        bKernel (pulledBackKernel 2 f D.Φ) s z z' -
          bKernel (fun r : ℝ => regularisedPulledBackKernel 2 χ
            (softCutoffScale σ N) f D.Φ r) s z z')
      (D.S N s Z)

/-- The right-hand side of the exact-Coulomb identity (TeX 3362–3365):
`B_N(A_t^d)(Z(0)) + m(A_t^d) + ∫_0^t ⟨P^d, T - T^d⟩ - ∫_0^t B_N(b-b^d)(Z(s))`. -/
noncomputable def exactCoulombRHS {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  pairKernelAverage (fun z z' : Phase => - D.ops.Pkernel N 0 t z z') Z +
    RieszChaos.m (A_t_R (D.ops.Ud N) t) +
    exactCoulombFirstIntegral D N t -
    exactCoulombSecondIntegral D t Z

/-- The first passage time of a real path `Λ` at `level`, stopped at the
horizon `T`: it is `sInf {t ∈ [0,T] | level ≤ Λ t}` when this set is
nonempty, and the horizon `T` otherwise.  It is total in all arguments. -/
noncomputable def softFirstPassage (Λ : ℝ → ℝ) (level T : ℝ) : ℝ := by
  classical
  exact if h : (Set.Icc (0 : ℝ) T ∩ Λ ⁻¹' Set.Ici level).Nonempty then
    sInf (Set.Icc (0 : ℝ) T ∩ Λ ⁻¹' Set.Ici level)
  else T

lemma softFirstPassage_mem_Icc (Λ : ℝ → ℝ) (level T : ℝ) (hT : 0 ≤ T) :
    softFirstPassage Λ level T ∈ Set.Icc (0 : ℝ) T := by
  classical
  unfold softFirstPassage
  by_cases h : (Set.Icc (0 : ℝ) T ∩ Λ ⁻¹' Set.Ici level).Nonempty
  · rw [dite_eq_left h]
    have hbdd : BddBelow (Set.Icc (0 : ℝ) T ∩ Λ ⁻¹' Set.Ici level) :=
      ⟨0, fun x hx => hx.1.1⟩
    refine ⟨?_, ?_⟩
    · exact le_csInf h (fun x hx => hx.1.1)
    · obtain ⟨x, hx⟩ := h
      exact (csInf_le hbdd hx).trans hx.1.2
  · rw [dite_eq_right h]
    exact ⟨hT, le_rfl⟩

/-- The stopped smallness assertion of the exact-Coulomb identity: for
every `ε > 0`, uniformly up to the first passage `softFirstPassage` of the
exact likelihood `Λ_{N,s}` at `γ log N`, the exact-Coulomb remainder is at
most `ε` with probability tending to one as `N → ∞` (under
`initialProductLaw (f 0) N`). -/
def ExactCoulombStoppedRemainderSmall {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ =>
      initialProductLaw (f 0) N
        {Z : Config N |
          ∃ t ∈ Set.Icc (0 : ℝ) T,
            t ≤ softFirstPassage
              (fun r : ℝ => exactCoulombLambda (D.S N) f r Z)
              (γ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda (D.S N) f t Z - exactCoulombRHS D N t Z|})
      atTop (𝓝 0)

/-- **OPEN analytic node (exact-Coulomb identity, TeX 3356–3366).**  For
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
  sorry

/-! ## Displayed error estimates of TeX 3369–3382 -/

/-- **OPEN analytic node (first integral bound, TeX 3369–3371).**  The first
integral in the exact-Coulomb identity is bounded by `C t`, uniformly in
`N ≥ 1` and `t ∈ [0,T]`, using `‖P_{s,t}^d‖_∞ ≲ d^{-1}` and
`‖K - K^d‖_1 ≲ d`. -/
theorem exactCoulomb_first_integral_bound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      |exactCoulombFirstIntegral D N t| ≤ C * t := by
  sorry

/-- The two-particle projection kernel `P^d (T^a - T^d) + (T^a - T^d)^* P^d`
of TeX 3374–3378, with truncation scale `a = N^{-2/3}` and `d = N^{-σ}`. -/
noncomputable def exactCoulombProjectionKernel {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) : Phase → Phase → ℝ :=
  let μ := vlasovMeasure f 0
  let P := D.ops.Pkernel N s t
  let Q : Phase → Phase → ℝ := fun z z' =>
    regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
      regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'
  fun z z' =>
    kernelComposition μ P Q z z' + kernelComposition μ (transposedKernel Q) P z z'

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
          C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  sorry

/-- The exact-Coulomb backward error `E_{s,t}` corresponding to
`eq:softerror` with the regularised kernel `K^d` and the exact Coulomb flow
and profile.  It is the `R = d_N`, `α = 2` instance of `backwardError` of
`RieszChaos.Estimates.Backward`, with `Pkernel` of the exact-Coulomb
operator family and the exact frame `Φ`. -/
noncomputable def exactCoulombBackwardQuadraticKernel {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) : Phase → Phase → ℝ :=
  let μ := vlasovMeasure f s
  let P : Phase → Phase → ℝ := fun z z' =>
    D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z')
  let Q : Phase → Phase → ℝ := fun z z' =>
    regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z' -
      linearisedKernel 2 f s z z'
  fun z z' =>
    kernelComposition μ P Q z z' +
      kernelComposition μ (transposedKernel Q) P z z'

/-- The transport derivative along the exact flow, with the `softTimeInterval`
convention (the `[0,T]` analogue of `particleTransportDerivative` in
`RieszChaos.Estimates.Micro`, TeX 376–382). -/
noncomputable def softTransportDerivative (T : ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (P : ℝ → Config N → ℝ)
    (s : ℝ) (Z : Config N) : ℝ :=
  derivWithin (fun r : ℝ => P r (S (r - s) Z)) (softTimeInterval T) s

noncomputable def exactCoulombBackwardError {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) : ℝ :=
  softTransportDerivative T (D.S N)
      (fun r Z => pairKernelAverage
        (fun z z' : Phase =>
          D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z +
    pairKernelAverage
      (bKernel (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s) Z +
    kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
      (pulledBackKernel 2 f D.Φ s) -
    pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t) Z

/-! ## Explicit truncated first-order transport operator -/

/-- The position tangent vector `(w, 0)` in phase space. -/
def phasePositionTangent (w : Pos) : Phase :=
  (w, (0 : Pos))

/-- The velocity tangent vector `(0, w)` in phase space. -/
def phaseVelocityTangent (w : Pos) : Phase :=
  ((0 : Pos), w)

/-- Directional derivative of a pair kernel `P` in the position component of
its first phase variable. -/
noncomputable def pairKernelPositionDerivFirst (P : Phase → Phase → ℝ)
    (z z' : Phase) (w : Pos) : ℝ :=
  fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (z, z')
    (phasePositionTangent w, (0 : Phase))

/-- Directional derivative of a pair kernel `P` in the velocity component of
its first phase variable. -/
noncomputable def pairKernelVelocityDerivFirst (P : Phase → Phase → ℝ)
    (z z' : Phase) (w : Pos) : ℝ :=
  fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (z, z')
    (phaseVelocityTangent w, (0 : Phase))

/-- Directional derivative of a pair kernel `P` in the position component of
its second phase variable. -/
noncomputable def pairKernelPositionDerivSecond (P : Phase → Phase → ℝ)
    (z z' : Phase) (w : Pos) : ℝ :=
  fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (z, z')
    ((0 : Phase), phasePositionTangent w)

/-- Directional derivative of a pair kernel `P` in the velocity component of
its second phase variable. -/
noncomputable def pairKernelVelocityDerivSecond (P : Phase → Phase → ℝ)
    (z z' : Phase) (w : Pos) : ℝ :=
  fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (z, z')
    ((0 : Phase), phaseVelocityTangent w)

/-- The physical exact-backward pair kernel at time `r`:
`Pkernel N r t` evaluated at the backward Vlasov characteristics
`Φ 0 r` of the two phase points. -/
noncomputable def exactCoulombPhysicalKernel {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (t r : ℝ) (z z' : Phase) : ℝ :=
  D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')

/-- The free-transport part of the explicit first-order operator: the
`r`-derivative of the physical kernel at fixed positions plus the velocity
terms `v_i · ∇_{x_i}` and `v_j · ∇_{x_j}` of the pair statistic
`N^{-1} ∑_{i<j} P(Z_i, Z_j)`. -/
noncomputable def exactCoulombFreeTransportTerm {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) : ℝ :=
  let P : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t s z z'
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then
      derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s +
        pairKernelPositionDerivFirst P (Z i) (Z j) (configVelocity Z i) +
        pairKernelPositionDerivSecond P (Z i) (Z j) (configVelocity Z j)
    else 0

/-- The truncated-force part of the explicit first-order operator: the
velocity-gradient terms of `N^{-1} ∑_{i<j} P(Z_i, Z_j)` multiplied by the
truncated acceleration `regularisedAcceleration χ a Z` with
`a = N^{-2/3}` (`K^a = regularisedKernel 2 χ a`). -/
noncomputable def exactCoulombTruncatedForceTerm {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (Z : Config N) : ℝ :=
  let P : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t s z z'
  let a : ℝ := exactTruncationScale N
  let acc : Fin N → Pos := fun i => regularisedAcceleration χ a Z i
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then
      pairKernelVelocityDerivFirst P (Z i) (Z j) (acc i) +
        pairKernelVelocityDerivSecond P (Z i) (Z j) (acc j)
    else 0

/-- The explicit first-order transport operator with the force
`K^a = regularisedKernel 2 χ a`, `a = N^{-2/3}`: free transport of the
physical pair kernel plus `K^a` in the velocity derivatives.  This replaces
the exact-flow derivative `softTransportDerivative` in the truncated
backward error. -/
noncomputable def exactCoulombTruncatedTransportOperator {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) : ℝ :=
  exactCoulombFreeTransportTerm D T N s t Z +
    exactCoulombTruncatedForceTerm D N s t Z

/-- The backward physical quadratic kernel `P Q + Q^* P` for an arbitrary
difference kernel `Q`, with `P = P_{s,t}^d` in physical variables and
integration against `μ = f_s dz`. -/
noncomputable def exactCoulombBackwardQuadraticKernelOf {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (Q : Phase → Phase → ℝ) : Phase → Phase → ℝ :=
  fun z z' =>
    kernelComposition (vlasovMeasure f s)
        (fun w w' => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w')) Q z z' +
      kernelComposition (vlasovMeasure f s) (transposedKernel Q)
        (fun w w' => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w')) z z'

/-- The exact backward difference kernel `T^d - T` (physical variables),
used in `exactCoulombBackwardQuadraticKernel`. -/
noncomputable def exactCoulombBackwardQExact {σ : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (N : ℕ) (s : ℝ) (z z' : Phase) : ℝ :=
  regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z' -
    linearisedKernel 2 f s z z'

/-- The truncated backward difference kernel `T^a - T^d` (physical
variables), with `a = N^{-2/3}` and `d = N^{-σ}`. -/
noncomputable def exactCoulombBackwardQTruncated {σ : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (N : ℕ) (s : ℝ) (z z' : Phase) : ℝ :=
  regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s z z' -
    regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z'

/-- The discarded backward difference kernel `T - T^a` (physical
variables). -/
noncomputable def exactCoulombBackwardQDiscarded {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (N : ℕ) (s : ℝ) (z z' : Phase) : ℝ :=
  linearisedKernel 2 f s z z' -
    regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s z z'

/-- The truncated backward quadratic kernel: the difference kernel is
`T^a - T^d` with `a = N^{-2/3}` and `d = N^{-σ}` (the same convention as
`exactCoulombProjectionKernel`). -/
noncomputable def exactCoulombBackwardTruncatedQuadraticKernel {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) : Phase → Phase → ℝ :=
  exactCoulombBackwardQuadraticKernelOf D N s t (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s)

/-- The discarded backward quadratic kernel: the difference kernel is
`T - T^a` (physical variables), so that `T - T^a` is confined to the
discarded error `E^disc` and does not appear in `E^trunc`. -/
noncomputable def exactCoulombBackwardDiscardedQuadraticKernel {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) : Phase → Phase → ℝ :=
  exactCoulombBackwardQuadraticKernelOf D N s t (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s)

/-- `exactCoulombBackwardQuadraticKernelOf` with `T^d - T` is the exact
backward quadratic kernel of `exactCoulombBackwardError`. -/
lemma exactCoulombBackwardQuadraticKernel_eq_of {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) :
    exactCoulombBackwardQuadraticKernel D N s t =
      exactCoulombBackwardQuadraticKernelOf D N s t
        (exactCoulombBackwardQExact (σ := σ) (χ := χ) (f := f) N s) := by
  rfl

/-- The truncated exact-Coulomb backward error `E^trunc`: the same
expression as `exactCoulombBackwardError`, with the exact-flow transport
derivative replaced by the explicit first-order operator
`exactCoulombTruncatedTransportOperator` (force `K^a`) and with `T_s`
replaced by `T_s^a` in the pairing and quadratic terms.  The quadratic
kernel here is `T^a - T^d` and enters with the positive sign; equivalently
`E^trunc` is `F^trunc + B_N(b_s^d) + <P,T_s^a> - B_N(P(T_s^d-T_s^a)
+ (T_s^d-T_s^a)^*P)`. -/
noncomputable def exactCoulombBackwardErrorTruncated {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) : ℝ :=
  exactCoulombTruncatedTransportOperator D T N s t Z +
    pairKernelAverage
      (bKernel (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s) Z +
    kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s) +
    pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z

/-- The discarded exact-Coulomb backward error `E^disc := E - E^trunc`. -/
noncomputable def exactCoulombBackwardErrorDisc {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) : ℝ :=
  exactCoulombBackwardError D T N s t Z -
    exactCoulombBackwardErrorTruncated D T N s t Z

/-- A double sum over ordered pairs `i < j` with `N ≤ 1` vanishes. -/
lemma sum_fin_fin_if_lt_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1)
    (g : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then g i j else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hnot : ¬ i < j := by
    intro hij
    have hi : (i : ℕ) < N := i.isLt
    have hj : (j : ℕ) < N := j.isLt
    omega
  simp [hnot]

/-- The explicit truncated free-transport term vanishes for `N ≤ 1`
(there are no pairs). -/
theorem exactCoulombFreeTransportTerm_eq_zero_of_le_one {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (hN : N ≤ 1) (s t : ℝ) (Z : Config N) :
    exactCoulombFreeTransportTerm D T N s t Z = 0 := by
  unfold exactCoulombFreeTransportTerm
  dsimp only
  have hsum := sum_fin_fin_if_lt_eq_zero_of_le_one hN
    (fun i j : Fin N =>
      derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s +
        pairKernelPositionDerivFirst
            (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
            (configVelocity Z i) +
        pairKernelPositionDerivSecond
            (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
            (configVelocity Z j))
  rw [hsum, mul_zero]

/-- The explicit truncated-force term vanishes for `N ≤ 1` (there are no
pairs). -/
theorem exactCoulombTruncatedForceTerm_eq_zero_of_le_one {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (hN : N ≤ 1) (s t : ℝ) (Z : Config N) :
    exactCoulombTruncatedForceTerm D N s t Z = 0 := by
  unfold exactCoulombTruncatedForceTerm
  dsimp only
  have hsum := sum_fin_fin_if_lt_eq_zero_of_le_one hN
    (fun i j : Fin N =>
      pairKernelVelocityDerivFirst
          (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
          (regularisedAcceleration χ (exactTruncationScale N) Z i) +
        pairKernelVelocityDerivSecond
          (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
          (regularisedAcceleration χ (exactTruncationScale N) Z j))
  rw [hsum, mul_zero]

/-- The explicit first-order truncated operator splits into its free
transport and truncated-force parts. -/
theorem exactCoulombTruncatedTransportOperator_eq {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) :
    exactCoulombTruncatedTransportOperator D T N s t Z =
      exactCoulombFreeTransportTerm D T N s t Z +
        exactCoulombTruncatedForceTerm D N s t Z := rfl

/-- The explicit truncated transport operator vanishes for `N ≤ 1`. -/
theorem exactCoulombTruncatedTransportOperator_eq_zero_of_le_one {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (hN : N ≤ 1) (s t : ℝ) (Z : Config N) :
    exactCoulombTruncatedTransportOperator D T N s t Z = 0 := by
  rw [exactCoulombTruncatedTransportOperator_eq,
    exactCoulombFreeTransportTerm_eq_zero_of_le_one D T N hN,
    exactCoulombTruncatedForceTerm_eq_zero_of_le_one D N hN]
  ring

/-- `E = E^trunc + E^disc`, by definition of `E^disc`. -/
theorem exactCoulombBackwardError_eq_truncated_add_disc {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) :
    exactCoulombBackwardError D T N s t Z =
      exactCoulombBackwardErrorTruncated D T N s t Z +
        exactCoulombBackwardErrorDisc D T N s t Z := by
  unfold exactCoulombBackwardErrorDisc
  ring

/-- The discarded error is the difference `E - E^trunc`. -/
theorem exactCoulombBackwardErrorDisc_eq_sub {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N) :
    exactCoulombBackwardErrorDisc D T N s t Z =
      exactCoulombBackwardError D T N s t Z -
        exactCoulombBackwardErrorTruncated D T N s t Z := rfl

/-- Pointwise kernel identity behind the split of `T - T^a` into the
discarded part: `(T^d - T) + (T^a - T^d) = -(T - T^a)`. -/
lemma exactCoulombQuadraticKernelDifference_split {σ : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ}
    (N : ℕ) (s : ℝ) (z z' : Phase) :
    (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z' -
        linearisedKernel 2 f s z z') +
      (regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s z z' -
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s z z') =
    - (linearisedKernel 2 f s z z' -
        regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s z z') := by
  ring

/-- Pointwise integrand identity for the composition `P Q`: the exact and
truncated quadratic integrands sum to minus the discarded integrand. -/
lemma exactCoulombQuadraticIntegrandFirst_split {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} {D : ExactCoulombSetup σ T0 χ f}
    (N : ℕ) (s t : ℝ) (z z' w : Phase) :
    (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
        (regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s w z' -
          linearisedKernel 2 f s w z')) +
      (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
        (regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s w z' -
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s w z')) =
    - (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
        (linearisedKernel 2 f s w z' -
          regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s w z')) := by
  ring

/-- Pointwise integrand identity for the transposed composition `Q^* P`. -/
lemma exactCoulombQuadraticIntegrandTransposed_split {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} {D : ExactCoulombSetup σ T0 χ f}
    (N : ℕ) (s t : ℝ) (z z' w : Phase) :
    ((regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s w z -
          linearisedKernel 2 f s w z) *
        D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')) +
      ((regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s w z -
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s w z) *
        D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')) =
    - ((linearisedKernel 2 f s w z -
          regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s w z) *
        D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')) := by
  ring

/-- The inner terminal supremum `sup_{s ≤ t ≤ T} |E_{s,t}|` of the
exact-Coulomb backward error, valued in `ℝ≥0∞` (cf. `backwardErrorInnerSup`
of `RieszChaos.Estimates.Backward`). -/
noncomputable def exactCoulombBackwardErrorInnerSup {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  sSup (Set.range fun t : Set.Icc s T =>
    ENNReal.ofReal |exactCoulombBackwardError D T N s t.1 Z|)

/-- The squared `L²(G_s)` norm of the terminal supremum of the
exact-Coulomb backward error, as a nonnegative Lebesgue integral in `ℝ≥0∞`.
For a finite nonnegative quantity this is the square of the `L²(G_s)` norm
appearing in `eq:softerror` (TeX 3165–3168). -/
noncomputable def exactCoulombBackwardErrorSquaredL2 {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z : Config N,
    (exactCoulombBackwardErrorInnerSup D T N s Z) ^ 2 ∂(productLaw f s N)

/-- The `L²(G_s)` norm of the terminal supremum of the exact-Coulomb
backward error, in `ℝ≥0∞` (the `(1/2)`-power of
`exactCoulombBackwardErrorSquaredL2`, matching the `L²(G_s)` norm in
`eq:softerror`, TeX 3165–3168). -/
noncomputable def exactCoulombBackwardErrorL2 {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) : ℝ≥0∞ :=
  (exactCoulombBackwardErrorSquaredL2 D T N s) ^ ((1 : ℝ) / 2)

/-- The inner terminal supremum `sup_{s ≤ t ≤ T} |E^trunc_{s,t}|` of the
truncated exact-Coulomb backward error, valued in `ℝ≥0∞`. -/
noncomputable def exactCoulombBackwardErrorTruncatedInnerSup {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  sSup (Set.range fun r : Set.Icc s T =>
    ENNReal.ofReal |exactCoulombBackwardErrorTruncated D T N s r.1 Z|)

/-- The squared `L²(G_s)` norm (`G_s = productLaw f s N`) of the terminal
supremum of the truncated exact-Coulomb backward error. -/
noncomputable def exactCoulombBackwardErrorTruncatedSquaredL2 {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z : Config N,
    (exactCoulombBackwardErrorTruncatedInnerSup D T N s Z) ^ 2
      ∂(productLaw f s N)

/-- The `L²(G_s)` norm (`G_s = productLaw f s N`) of the terminal supremum
of the truncated exact-Coulomb backward error, as an `ℝ≥0∞` quantity. -/
noncomputable def exactCoulombBackwardErrorTruncatedL2 {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) : ℝ≥0∞ :=
  (exactCoulombBackwardErrorTruncatedSquaredL2 D T N s) ^ ((1 : ℝ) / 2)

/-- The inner terminal supremum `sup_{s ≤ t ≤ T} |E^disc_{s,t}|` of the
discarded exact-Coulomb backward error, valued in `ℝ≥0∞`. -/
noncomputable def exactCoulombBackwardErrorDiscInnerSup {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  sSup (Set.range fun r : Set.Icc s T =>
    ENNReal.ofReal |exactCoulombBackwardErrorDisc D T N s r.1 Z|)

/-- The `L¹(G_s)` norm (`G_s = productLaw f s N`) of the terminal supremum
of the discarded exact-Coulomb backward error, as a nonnegative Lebesgue
integral in `ℝ≥0∞`. -/
noncomputable def exactCoulombBackwardErrorDiscL1 {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z : Config N, exactCoulombBackwardErrorDiscInnerSup D T N s Z
    ∂(productLaw f s N)

/-- The displayed truncated error factor of TeX 3380–3382:
`N^{-1/2} d^{-1} a^{-1/2} + N^{-1} d^{-3} a^{-1/2}`, with
`d = N^{-σ}` and `a = N^{-2/3}`. -/
noncomputable def exactCoulombErrorFactor (σ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ)) * (softCutoffScale σ N) ^ (-1 : ℝ) *
      (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) +
    (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-3 : ℝ) *
      (exactTruncationScale N) ^ (-(1 / 2 : ℝ))

/-- The same factor with an explicit power of `1 + log N`, recording the
"up to logarithms" phrasing of TeX 3379. -/
noncomputable def exactCoulombErrorFactorLog (σ : ℝ) (N k : ℕ) : ℝ :=
  (1 + Real.log (N : ℝ)) ^ k * exactCoulombErrorFactor σ N

/-- The displayed discarded-force factor of TeX 3385–3392:
`a d^{-3} + sqrt N · a d^{-1}`, with `d = N^{-σ}` and `a = N^{-2/3}`. -/
noncomputable def exactCoulombDiscardFactor (σ : ℝ) (N : ℕ) : ℝ :=
  exactTruncationScale N * (softCutoffScale σ N) ^ (-3 : ℝ) +
    Real.sqrt (N : ℝ) * exactTruncationScale N *
      (softCutoffScale σ N) ^ (-1 : ℝ)

/-- The discarded-force factor with an explicit power of `1 + log N`. -/
noncomputable def exactCoulombDiscardFactorLog (σ : ℝ) (N k : ℕ) : ℝ :=
  (1 + Real.log (N : ℝ)) ^ k * exactCoulombDiscardFactor σ N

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
  sorry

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
  sorry

/-! ## Degenerate parameters of the exact-Coulomb scales -/

@[simp] lemma exactTruncationScale_zero : exactTruncationScale 0 = 0 := by
  unfold exactTruncationScale
  simp only [Nat.cast_zero]
  exact Real.zero_rpow (by norm_num)

lemma exactTruncationScale_pos {N : ℕ} (hN : 0 < N) : 0 < exactTruncationScale N := by
  unfold exactTruncationScale
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

@[simp] lemma exactTruncationScale_one : exactTruncationScale 1 = 1 := by
  unfold exactTruncationScale
  simp [Real.one_rpow]

lemma exactCoulombErrorFactor_zero {σ : ℝ} (hσ : 0 < σ) :
    exactCoulombErrorFactor σ 0 = 0 := by
  unfold exactCoulombErrorFactor
  simp only [Nat.cast_zero, exactTruncationScale_zero, softCutoffScale_zero hσ]
  have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
  rw [h0]
  norm_num

@[simp] lemma exactCoulombErrorFactor_one (σ : ℝ) :
    exactCoulombErrorFactor σ 1 = 2 := by
  unfold exactCoulombErrorFactor
  simp [exactTruncationScale, softCutoffScale_one, Real.one_rpow]
  norm_num

lemma exactCoulombErrorFactor_nonneg (σ : ℝ) (N : ℕ) :
    0 ≤ exactCoulombErrorFactor σ N := by
  unfold exactCoulombErrorFactor
  have hNpow0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hNpow1 : 0 ≤ (N : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hd1 : 0 ≤ (softCutoffScale σ N) ^ (-1 : ℝ) :=
    Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
  have hd3 : 0 ≤ (softCutoffScale σ N) ^ (-3 : ℝ) :=
    Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
  have ha : 0 ≤ (exactTruncationScale N) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (by unfold exactTruncationScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _) _
  exact add_nonneg (mul_nonneg (mul_nonneg hNpow0 hd1) ha)
    (mul_nonneg (mul_nonneg hNpow1 hd3) ha)

lemma one_add_log_nat_nonneg (N : ℕ) : 0 ≤ 1 + Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
    linarith [Real.log_nonneg hNge]

lemma exactCoulombErrorFactorLog_nonneg {σ : ℝ} (N k : ℕ) :
    0 ≤ exactCoulombErrorFactorLog σ N k := by
  unfold exactCoulombErrorFactorLog
  exact mul_nonneg (pow_nonneg (one_add_log_nat_nonneg N) k)
    (exactCoulombErrorFactor_nonneg σ N)

lemma exactTruncationScale_nonneg (N : ℕ) : 0 ≤ exactTruncationScale N := by
  unfold exactTruncationScale
  exact Real.rpow_nonneg (Nat.cast_nonneg N) _

@[simp] lemma exactCoulombDiscardFactor_zero {σ : ℝ} (hσ : 0 < σ) :
    exactCoulombDiscardFactor σ 0 = 0 := by
  unfold exactCoulombDiscardFactor
  simp only [Nat.cast_zero, exactTruncationScale_zero, softCutoffScale_zero hσ,
    Real.sqrt_zero]
  have h3 : (0 : ℝ) ^ (-3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have h1 : (0 : ℝ) ^ (-1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  rw [h3, h1]
  norm_num

@[simp] lemma exactCoulombDiscardFactor_one (σ : ℝ) :
    exactCoulombDiscardFactor σ 1 = 2 := by
  unfold exactCoulombDiscardFactor
  simp [exactTruncationScale, softCutoffScale_one, Real.one_rpow]
  norm_num

lemma exactCoulombDiscardFactor_nonneg (σ : ℝ) (N : ℕ) :
    0 ≤ exactCoulombDiscardFactor σ N := by
  unfold exactCoulombDiscardFactor
  have ha : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
  have hd3 : 0 ≤ (softCutoffScale σ N) ^ (-3 : ℝ) :=
    Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
  have hd1 : 0 ≤ (softCutoffScale σ N) ^ (-1 : ℝ) :=
    Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
  have hsqrt : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  exact add_nonneg (mul_nonneg ha hd3)
    (mul_nonneg (mul_nonneg hsqrt ha) hd1)

lemma exactCoulombDiscardFactorLog_nonneg {σ : ℝ} (N k : ℕ) :
    0 ≤ exactCoulombDiscardFactorLog σ N k := by
  unfold exactCoulombDiscardFactorLog
  exact mul_nonneg (pow_nonneg (one_add_log_nat_nonneg N) k)
    (exactCoulombDiscardFactor_nonneg σ N)


/-! ## Support lemmas: linearity and the split of `E^disc` -/

/-- Linearity of the kernel composition in its right-hand kernel under
integrability. -/
lemma kernelComposition_sub_right {μ : Measure Phase}
    {P Q₁ Q₂ : Phase → Phase → ℝ} {z z' : Phase}
    (h₁ : Integrable (fun w : Phase => P z w * Q₁ w z') μ)
    (h₂ : Integrable (fun w : Phase => P z w * Q₂ w z') μ) :
    kernelComposition μ P (fun w w' => Q₁ w w' - Q₂ w w') z z' =
      kernelComposition μ P Q₁ z z' - kernelComposition μ P Q₂ z z' := by
  unfold kernelComposition
  have hfun : (fun w : Phase => P z w * (Q₁ w z' - Q₂ w z')) =
      fun w : Phase => P z w * Q₁ w z' - P z w * Q₂ w z' := by
    funext w
    ring
  rw [hfun, integral_sub h₁ h₂]

/-- Linearity of the kernel composition in its right-hand kernel under
integrability (sum form). -/
lemma kernelComposition_add_right {μ : Measure Phase}
    {P Q₁ Q₂ : Phase → Phase → ℝ} {z z' : Phase}
    (h₁ : Integrable (fun w : Phase => P z w * Q₁ w z') μ)
    (h₂ : Integrable (fun w : Phase => P z w * Q₂ w z') μ) :
    kernelComposition μ P (fun w w' => Q₁ w w' + Q₂ w w') z z' =
      kernelComposition μ P Q₁ z z' + kernelComposition μ P Q₂ z z' := by
  unfold kernelComposition
  have hfun : (fun w : Phase => P z w * (Q₁ w z' + Q₂ w z')) =
      fun w : Phase => P z w * Q₁ w z' + P z w * Q₂ w z' := by
    funext w
    ring
  rw [hfun, integral_add h₁ h₂]

/-- Linearity of the transposed kernel composition in its right-hand kernel
under integrability. -/
lemma kernelComposition_transposed_sub_right {μ : Measure Phase}
    {P Q₁ Q₂ : Phase → Phase → ℝ} {z z' : Phase}
    (h₁ : Integrable (fun w : Phase => Q₁ w z * P w z') μ)
    (h₂ : Integrable (fun w : Phase => Q₂ w z * P w z') μ) :
    kernelComposition μ (transposedKernel (fun w w' => Q₁ w w' - Q₂ w w')) P z z' =
      kernelComposition μ (transposedKernel Q₁) P z z' -
        kernelComposition μ (transposedKernel Q₂) P z z' := by
  unfold kernelComposition transposedKernel
  have hfun : (fun w : Phase => (Q₁ w z - Q₂ w z) * P w z') =
      fun w : Phase => Q₁ w z * P w z' - Q₂ w z * P w z' := by
    funext w
    ring
  rw [hfun, integral_sub h₁ h₂]

/-- Linearity of the transposed kernel composition in its right-hand kernel
under integrability (sum form). -/
lemma kernelComposition_transposed_add_right {μ : Measure Phase}
    {P Q₁ Q₂ : Phase → Phase → ℝ} {z z' : Phase}
    (h₁ : Integrable (fun w : Phase => Q₁ w z * P w z') μ)
    (h₂ : Integrable (fun w : Phase => Q₂ w z * P w z') μ) :
    kernelComposition μ (transposedKernel (fun w w' => Q₁ w w' + Q₂ w w')) P z z' =
      kernelComposition μ (transposedKernel Q₁) P z z' +
        kernelComposition μ (transposedKernel Q₂) P z z' := by
  unfold kernelComposition transposedKernel
  have hfun : (fun w : Phase => (Q₁ w z + Q₂ w z) * P w z') =
      fun w : Phase => Q₁ w z * P w z' + Q₂ w z * P w z' := by
    funext w
    ring
  rw [hfun, integral_add h₁ h₂]

/-- Negation of the kernel composition in its right-hand kernel. -/
lemma kernelComposition_neg_right {μ : Measure Phase}
    {P Q : Phase → Phase → ℝ} {z z' : Phase} :
    kernelComposition μ P (fun w w' => -Q w w') z z' =
      -kernelComposition μ P Q z z' := by
  unfold kernelComposition
  have hfun : (fun w : Phase => P z w * -Q w z') =
      fun w : Phase => -(P z w * Q w z') := by
    funext w
    ring
  rw [hfun, integral_neg]

/-- Negation of the transposed kernel composition in its right-hand kernel. -/
lemma kernelComposition_transposed_neg_right {μ : Measure Phase}
    {P Q : Phase → Phase → ℝ} {z z' : Phase} :
    kernelComposition μ (transposedKernel (fun w w' => -Q w w')) P z z' =
      -kernelComposition μ (transposedKernel Q) P z z' := by
  unfold kernelComposition transposedKernel
  have hfun : (fun w : Phase => (-Q w z) * P w z') =
      fun w : Phase => -(Q w z * P w z') := by
    funext w
    ring
  rw [hfun, integral_neg]

/-- Integrability of the two compositions of a difference kernel `Q` with
the backward physical kernel `P^d` at fixed `(z,z')`. -/
def ExactCoulombQuadraticIntegrableOn {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (z z' : Phase) (Q : Phase → Phase → ℝ) : Prop :=
  Integrable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) * Q w z')
      (vlasovMeasure f s) ∧
    Integrable (fun w : Phase =>
      Q w z * D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z'))
      (vlasovMeasure f s)

/-- Linearity of the backward quadratic kernel `P Q + Q^* P` in the
difference kernel `Q` under integrability. -/
lemma exactCoulombBackwardQuadraticKernelOf_sub_apply {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (Q₁ Q₂ : Phase → Phase → ℝ) (z z' : Phase)
    (h₁ : Integrable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) * Q₁ w z')
      (vlasovMeasure f s))
    (h₂ : Integrable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) * Q₂ w z')
      (vlasovMeasure f s))
    (h₃ : Integrable (fun w : Phase =>
      Q₁ w z * D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z'))
      (vlasovMeasure f s))
    (h₄ : Integrable (fun w : Phase =>
      Q₂ w z * D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z'))
      (vlasovMeasure f s)) :
    exactCoulombBackwardQuadraticKernelOf D N s t
        (fun w w' => Q₁ w w' - Q₂ w w') z z' =
      exactCoulombBackwardQuadraticKernelOf D N s t Q₁ z z' -
        exactCoulombBackwardQuadraticKernelOf D N s t Q₂ z z' := by
  unfold exactCoulombBackwardQuadraticKernelOf
  have hfirst := kernelComposition_sub_right
    (μ := vlasovMeasure f s)
    (P := fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))
    (Q₁ := Q₁) (Q₂ := Q₂) (z := z) (z' := z') h₁ h₂
  have hsecond := kernelComposition_transposed_sub_right
    (μ := vlasovMeasure f s)
    (P := fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))
    (Q₁ := Q₁) (Q₂ := Q₂) (z := z) (z' := z') h₃ h₄
  rw [hfirst, hsecond]
  ring

/-- Linearity of the backward quadratic kernel in the difference kernel
under integrability (sum form). -/
lemma exactCoulombBackwardQuadraticKernelOf_add_apply {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (Q₁ Q₂ : Phase → Phase → ℝ) (z z' : Phase)
    (h₁ : Integrable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) * Q₁ w z')
      (vlasovMeasure f s))
    (h₂ : Integrable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) * Q₂ w z')
      (vlasovMeasure f s))
    (h₃ : Integrable (fun w : Phase =>
      Q₁ w z * D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z'))
      (vlasovMeasure f s))
    (h₄ : Integrable (fun w : Phase =>
      Q₂ w z * D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z'))
      (vlasovMeasure f s)) :
    exactCoulombBackwardQuadraticKernelOf D N s t
        (fun w w' => Q₁ w w' + Q₂ w w') z z' =
      exactCoulombBackwardQuadraticKernelOf D N s t Q₁ z z' +
        exactCoulombBackwardQuadraticKernelOf D N s t Q₂ z z' := by
  unfold exactCoulombBackwardQuadraticKernelOf
  have hfirst := kernelComposition_add_right
    (μ := vlasovMeasure f s)
    (P := fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))
    (Q₁ := Q₁) (Q₂ := Q₂) (z := z) (z' := z') h₁ h₂
  have hsecond := kernelComposition_transposed_add_right
    (μ := vlasovMeasure f s)
    (P := fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))
    (Q₁ := Q₁) (Q₂ := Q₂) (z := z) (z' := z') h₃ h₄
  rw [hfirst, hsecond]
  ring

/-- Negation of the backward quadratic kernel in the difference kernel
under integrability. -/
lemma exactCoulombBackwardQuadraticKernelOf_neg_apply {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (Q : Phase → Phase → ℝ) (z z' : Phase) :
    exactCoulombBackwardQuadraticKernelOf D N s t
        (fun w w' => -Q w w') z z' =
      -exactCoulombBackwardQuadraticKernelOf D N s t Q z z' := by
  unfold exactCoulombBackwardQuadraticKernelOf
  rw [kernelComposition_neg_right,
    kernelComposition_transposed_neg_right]
  ring

/-- Pointwise split of the exact backward quadratic kernel into the
discarded (`T - T^a`) and truncated (`T^a - T^d`) quadratic kernels:
`Q_{exact} + Q_{disc} + Q_{trunc} = 0`, hence
`quad_exact = -(quad_disc + quad_trunc)`. -/
lemma exactCoulombBackwardQuadraticKernel_split_apply {σ T0 : ℝ}
    {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (z z' : Phase)
    (hDisc : ExactCoulombQuadraticIntegrableOn D N s t z z'
      (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))
    (hTrunc : ExactCoulombQuadraticIntegrableOn D N s t z z'
      (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s)) :
    exactCoulombBackwardQuadraticKernel D N s t z z' =
      -(exactCoulombBackwardDiscardedQuadraticKernel D N s t z z' +
        exactCoulombBackwardTruncatedQuadraticKernel D N s t z z') := by
  have hQ : exactCoulombBackwardQExact (σ := σ) (χ := χ) (f := f) N s =
      fun w w' : Phase =>
        -(exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w w' +
          exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w w') := by
    funext w w'
    unfold exactCoulombBackwardQExact exactCoulombBackwardQDiscarded
      exactCoulombBackwardQTruncated
    ring
  rw [exactCoulombBackwardQuadraticKernel_eq_of D N s t, hQ]
  rw [exactCoulombBackwardQuadraticKernelOf_neg_apply D N s t _ z z']
  rw [exactCoulombBackwardQuadraticKernelOf_add_apply D N s t _ _ z z'
    hDisc.1 hTrunc.1 hDisc.2 hTrunc.2]
  unfold exactCoulombBackwardDiscardedQuadraticKernel
    exactCoulombBackwardTruncatedQuadraticKernel
  ring

/-- Linearity of `pairKernelAverage` under pointwise addition. -/
lemma pairKernelAverage_add_kernels {N : ℕ} (P Q : Phase → Phase → ℝ)
    (Z : Config N) :
    pairKernelAverage (fun z z' => P z z' + Q z z') Z =
      pairKernelAverage P Z + pairKernelAverage Q Z := by
  unfold pairKernelAverage
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
      if i < j then (P (Z i) (Z j) + Q (Z i) (Z j)) else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i < j then P (Z i) (Z j) else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then Q (Z i) (Z j) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hsum, mul_add]

/-- Negation of `pairKernelAverage`. -/
lemma pairKernelAverage_neg_kernel {N : ℕ} (P : Phase → Phase → ℝ)
    (Z : Config N) :
    pairKernelAverage (fun z z' => -P z z') Z =
      -pairKernelAverage P Z := by
  unfold pairKernelAverage
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
      if i < j then -(P (Z i) (Z j)) else 0) =
      -(∑ i : Fin N, ∑ j : Fin N, if i < j then P (Z i) (Z j) else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hsum]
  ring


/-- Splitting the exact backward quadratic pair average into the discarded
and truncated parts under integrability. -/
lemma pairKernelAverage_quadratic_split {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t : ℝ) (Z : Config N)
    (hQuad : ∀ i j : Fin N, i < j →
      ExactCoulombQuadraticIntegrableOn D N s t (Z i) (Z j)
          (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) ∧
        ExactCoulombQuadraticIntegrableOn D N s t (Z i) (Z j)
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s)) :
    pairKernelAverage (exactCoulombBackwardQuadraticKernel D N s t) Z =
      -(pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z +
        pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) := by
  have hmain :
      (∑ i : Fin N, ∑ j : Fin N,
          if i < j then exactCoulombBackwardQuadraticKernel D N s t (Z i) (Z j) else 0) =
        -((∑ i : Fin N, ∑ j : Fin N,
            if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0) +
          (∑ i : Fin N, ∑ j : Fin N,
            if i < j then exactCoulombBackwardTruncatedQuadraticKernel D N s t (Z i) (Z j) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      rw [exactCoulombBackwardQuadraticKernel_split_apply D N s t (Z i) (Z j)
        (hQuad i j hij).1 (hQuad i j hij).2]
    · simp [hij]
  unfold pairKernelAverage
  rw [hmain]
  ring

/-- Decomposition of the discarded error `E^disc = E - E^trunc`: it consists
of the difference between the exact-flow transport derivative and the
explicit truncated first-order operator, the difference of the pairings
`T - T^a`, and the discarded quadratic kernel with `T - T^a`.  In
particular `T - T^a` appears only here and not in `E^trunc`. -/
lemma exactCoulombBackwardErrorDisc_eq_decomposition {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N)
    (hQuad : ∀ i j : Fin N, i < j →
      ExactCoulombQuadraticIntegrableOn D N s t (Z i) (Z j)
          (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) ∧
        ExactCoulombQuadraticIntegrableOn D N s t (Z i) (Z j)
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s)) :
    exactCoulombBackwardErrorDisc D T N s t Z =
      (softTransportDerivative T (D.S N)
          (fun r Z => pairKernelAverage
            (fun z z' : Phase =>
              D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z -
        exactCoulombTruncatedTransportOperator D T N s t Z) +
      (kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (pulledBackKernel 2 f D.Φ s) -
        kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s)) +
      pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z := by
  have hsplit := pairKernelAverage_quadratic_split D N s t Z hQuad
  unfold exactCoulombBackwardErrorDisc exactCoulombBackwardError
    exactCoulombBackwardErrorTruncated
  rw [hsplit]
  ring

end RieszChaos
