module

public import RieszChaos.Soft.Setup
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
the horizon `[0,T]` by `softFirstPassage`.  The estimates of TeX 3369–3382
are stated separately as explicit OPEN analytic nodes:

* `exactCoulomb_first_integral_bound`: the first integral is bounded by
  `C t` (`‖P_{s,t}^d‖_∞ ≲ d^{-1}`, `‖K-K^d‖_1 ≲ d`, TeX 3369–3371);
* `exactCoulomb_projection_bound`: the two-particle projection kernel of
  `P^d` with `T^a - T^d` and its transpose has second norm
  `O(d √ℓ)` (`a = N^{-2/3}`, TeX 3374–3378);
* `exactCoulomb_softerror_bound_displayed`: the `eq:softerror` error of the
  exact-Coulomb comparison is bounded by the displayed quantity
  `C(N^{-1/2} d^{-1} a^{-1/2} + N^{-1} d^{-3} a^{-1/2})`
  (TeX 3379–3382), with `exactCoulomb_softerror_bound_log` recording the
  "up to logarithms" variant with an explicit `(1 + log N)^k` factor.

All definitions are total.  Degenerate parameters: `N = 0, 1` have
`ℓ_N = 0`, and `d_0 = 0`; the estimates are asserted for sufficiently large
`N` (`1 ≤ N` or `2 ≤ N`), and `a_N = N^{-2/3}` is only used for `N ≥ 2`.
Existence of the exact Vlasov frame and of the regularised operator/Pkernel
data is separated into explicit OPEN nodes; no cited theorem is used as an
axiom and no hypothesis of `ExactCoulombSetup` is an assertion of the paper
that is hidden inside the theorem's conclusion.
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

/-- **OPEN existence node (exact Vlasov characteristics on `[0,T0]`).**
Under the smooth positive exact profile assumptions, the characteristic flow
of the exact Coulomb Vlasov equation exists on the common interval
`[0,T0]` with the properties of `IsSoftVlasovFrameOn`.  The corresponding
node for `[0,T+1]` is `exists_vlasovFrame` in `Setting/Linearised`; this one
is on the exact interval `[0,T0]` of Section 8 and is not proved here. -/
theorem exists_softVlasovFrame {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsSoftVlasovFrameOn T0 f Φ := by
  sorry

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
`P^d = I-(U^d)^*U^d` with `‖P^d‖_∞ ≲ d^{-1}`, separate centring/symmetry,
and spectral resolutions of `A_t^d = -P^d_{0,t}` exist on `[0,T0]`.  This
is the regularised backward-data package of TeX 496–505/3357–3371 adapted
to the exact profile and the interval `[0,T0]`; it is not proved here. -/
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

/-- The displayed error factor of TeX 3380–3382:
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

/-- **OPEN analytic node (`eq:softerror` error bound, TeX 3379–3382).**
For fixed `T ∈ (0,T0]`, the exact-Coulomb errors are eventually bounded,
uniformly in `s ∈ [0,T]`, by the displayed scale with `d=N^{-σ}` and
`a=N^{-2/3}`, up to logarithms. The explicit `(1+log N)^k` factor formalises
"up to logarithms"; no stronger constant-only bound is asserted. -/
theorem exactCoulomb_softerror_bound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      exactCoulombBackwardErrorL2 D T N s ≤
        ENNReal.ofReal (C * exactCoulombErrorFactorLog σ N k) := by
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


end RieszChaos
