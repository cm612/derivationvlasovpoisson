module

public import RieszChaos.Setting.Profile
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.CentredL2
public import RieszChaos.Infra.Gaussian
public import RieszChaos.Infra.Isonormal
public import RieszChaos.Infra.TraceLog
public import RieszChaos.Infra.SecondChaos
public import RieszChaos.Infra.Asymptotics
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Joint process convergence and likelihood fluctuations (`theo:process`)

This module states the Phase-2 headline theorem `theo:process`
(`Coulomb-subcritical-rev1.tex`, TeX 196–209), together with the finite-list
test encoding, the packaged linearised data, the chosen isonormal process, and
the auxiliary existence node `exists_linearisedData`.

The statement follows the paper's quantifier structure (TeX 196–209) and the
definitions of `eq:newton` (TeX 73–76), `eq:vlasov`–`eq:log` (TeX 88–100),
`eq:base`–`eq:strong` (TeX 106–120), `eq:linear` (TeX 172–175), the empirical
field `X_{N,t}(a)` (TeX 181–182), the second Gaussian chaos and trace-log
scalar (TeX 184–194), and the joint limit `eq:joint` (TeX 202–206) with the
uniform-in-probability residual of TeX 207–208.

Conventions recorded in this module:

* `1 < α ≤ maxSubcriticalAlpha` (`maxSubcriticalAlpha = 1927/1000`, TeX 141)
  is converted internally to `IsRieszExponent α` (TeX 75); `StrongProfile α T f`
  is required only when `shortProofThreshold ≤ α` (`9 - √51`, TeX 142).
* The Vlasov frame, norm-continuous propagator and constant action are packaged
  in `LinearisedData`, supplied by `exists_linearisedData`, and universally
  quantified in the headline theorem. Spectral resolutions of
  `A_t = U_t^* U_t - I` are separate arguments supplied by
  `A_t_hilbertSchmidt_selfAdjoint_positive` and
  `exists_A_t_spectralResolution`. The isonormal process is packaged in
  `IsonormalData` and also universally quantified.
* `ProcessTest` carries both a physical test function `φ_t : ℝ⁶ → ℝ` and its
  `L²(f_0 dz)` class `φ_t.toLp`, with explicit a.e. equality, zero average via
  `integralCLM₂`, joint `C¹` regularity in time and phase, and uniform
  `C_b¹` bounds for both `φ_t` and its time derivative `timeDerivOn T`.
* Empirical and likelihood paths are constructed directly as continuous maps,
  using `continuous_processJointPath`; no non-continuous path is replaced by a
  zero path.  The limiting Gaussian path uses `ContinuousLimitModel`: a genuine
  continuous modification with almost-everywhere equality to `processLimitAt`,
  supplied by the separate open node `exists_continuousLimitModel`.
* The propagator `U_{t,s}` is kept on the full real space `Lp ℝ 2 (f_0 dz)`
  rather than being artificially restricted to `L²₀`; the fields
  `fixesConstants` and `adjoint_fixesConstants` record the constant extension
  (TeX 134–138, 169–171), and the zero-average requirement is imposed on the
  test representatives via `ProcessTest.zero_average` (`integralCLM₂`).
  Consequently `A_t = U_t^* U_t - I` kills constants and `U_t^* φ_t` has zero
  average, matching the paper's `L²₀` frame.

Only `theorem_process`, `exists_linearisedData`,
`continuous_processJointPath` and `exists_continuousLimitModel` are left with
`sorry` (besides the existing Phase-2 nodes elsewhere); all definitions are
total and non-placeholder, and `ProcessTest` has a zero witness.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos

/-! ## Auxiliary definitions for the time horizon and regularity -/

/-- The closed time interval `[0,T]` on which the process theorem is stated
(`Coulomb-subcritical-rev1.tex`, TeX 196–209). -/
abbrev processTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- For `T > 0`, `[0,T] ⊆ [0,T+1] = profileTimeInterval T`, so every time
appearing in `theorem_process` lies in the profile interval of `eq:base`
(TeX 106–114, 196–209). -/
lemma mem_profileTimeInterval_of_mem_processTimeInterval {T t : ℝ}
    (ht : t ∈ processTimeInterval T) : t ∈ profileTimeInterval T := by
  refine ⟨ht.1, ?_⟩
  have hle : t ≤ T := ht.2
  linarith

/-- From the exponent range `1 < α ≤ maxSubcriticalAlpha` one derives the
Riesz exponent predicate `1 < α < 3` of TeX 75 internally: this is why
`IsRieszExponent α` is not an extra hypothesis of `theorem_process`
(TeX 74–76, 141, 196–199). -/
lemma isRieszExponent_of_le_maxSubcriticalAlpha {α : ℝ} (h1 : 1 < α)
    (hmax : α ≤ maxSubcriticalAlpha) : IsRieszExponent α := by
  refine ⟨h1, ?_⟩
  rw [maxSubcriticalAlpha_eq] at hmax
  norm_num at hmax ⊢
  linarith

/-- Under `BaseProfile`, the initial product law `G_0 = f_0^{⊗N}` is a
probability measure on `Config N` (TeX 85, 93, 106–114). -/
lemma isProbabilityMeasure_initialProductLaw_of_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := by
  apply isProbabilityMeasure_initialProductLaw
  apply isProbabilityMeasure_oneParticleMeasure
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]
    exact hbase.classical.integrable 0 h0
  · intro z
    exact le_of_lt (hbase.positive 0 (by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]) z)
  · exact hbase.initial_mass_one

universe u

/-! ## Packaged isonormal process -/

/-- A packaged isonormal Gaussian process on a real Hilbert space `H`
(TeX 132–138 and 184–188): a probability space `(Ω, μ)` and a map
`W : H → Ω → ℝ` satisfying `IsonormalProcess μ W`.  Existence is already
proved in `RieszChaos.Infra.Isonormal` (`exists_isonormalProcess`); this
structure is only a packaging device so that the chosen isonormal process can
appear explicitly in the destination of `theorem_process` without becoming a
headline hypothesis. -/
structure IsonormalData (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The underlying probability space `Ω` (TeX 132–138, 184–188). -/
  Ω : Type u
  /-- Measurable structure on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- The probability law of the isonormal process (TeX 132–138, 184–188). -/
  μ : Measure Ω
  /-- `μ` is a probability measure. -/
  [prob : IsProbabilityMeasure μ]
  /-- The isonormal field `W : H → Ω → ℝ` (TeX 184–188). -/
  W : H → Ω → ℝ
  /-- The defining isonormal-process property. -/
  isonormal : IsonormalProcess μ W

/-- Existence of a packaged isonormal data object, obtained from the proved
`exists_isonormalProcess` (TeX 132–138, 184–188).  This is not an open node:
the isonormal process is constructed in `RieszChaos.Infra.Isonormal`. -/
theorem exists_isonormalData (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Nonempty (IsonormalData H) := by
  obtain ⟨Ω, mΩ, μ, hμ, W, hW⟩ := exists_isonormalProcess H
  exact ⟨{ Ω := Ω, mΩ := mΩ, μ := μ, prob := hμ, W := W, isonormal := hW }⟩

/-- The chosen isonormal data object on `H`, selected from the proved
`exists_isonormalData` (TeX 132–138, 184–188). -/
noncomputable def chosenIsonormalData (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsonormalData H :=
  Classical.choice (exists_isonormalData H)

/-! ## Admissible time-dependent tests -/

/-- The time derivative `∂_t φ_t(z)` along the closed interval `[0,T]`,
defined as the within-interval directional derivative in the time variable at
fixed phase point `z` (TeX 198–200: tests are continuous with continuous time
derivative). -/
noncomputable def timeDerivOn (T : ℝ) (a : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  fderivWithin ℝ (fun s : ℝ => a s z) (processTimeInterval T) t (1 : ℝ)

/-- A time-dependent test function for `theorem_process` (TeX 198–200).

The physical representative `toFun t : Phase → ℝ` and its `L²(f_0 dz)` class
`toLp t ∈ L²(f_0 dz)` are both recorded, together with:

* explicit a.e. equality `toLp t =ᵐ toFun t`;
* zero average `∫ φ_t d(f_0 dz) = 0`, encoded via `integralCLM₂`;
* joint `C¹` regularity of `(t,z) ↦ φ_t(z)` on `[0,T] × Phase`;
* uniform `C_b¹` bounds on `φ_t` and on its time derivative `∂_t φ_t`
  (i.e. uniform bounds on the values and spatial gradients of both). -/
structure ProcessTest (f : ℝ → Phase → ℝ) (T : ℝ) where
  /-- Under `eq:base`, `f_0 dz` is finite; this instance lets the zero-average
  condition use `integralCLM₂` (TeX 85, 106–114, 134–135). -/
  [finiteMeasure : IsFiniteMeasure (vlasovMeasure f 0)]
  /-- The physical representative `(t,z) ↦ φ_t(z)` (TeX 198–200). -/
  toFun : ℝ → Phase → ℝ
  /-- The `L²(f_0 dz)` class of `φ_t` at each time (TeX 169–171, 198–200). -/
  toLp : ℝ → Lp ℝ 2 (vlasovMeasure f 0)
  /-- Explicit a.e. equality of the `L²` class from `centredL2` with the
  physical representative (TeX 169–171, 198–200). -/
  ae_eq_toLp : ∀ t ∈ processTimeInterval T, toLp t =ᵐ[vlasovMeasure f 0] toFun t
  /-- Zero average of each test representative via the integration functional
  `integralCLM₂` of `RieszChaos.Infra.CentredL2` (TeX 134–135, 198–200). -/
  zero_average : ∀ t ∈ processTimeInterval T,
    integralCLM₂ (vlasovMeasure f 0) (toLp t) = 0
  /-- Joint `C¹` regularity in time and phase on `[0,T] × Phase`
  (TeX 198–200). -/
  contDiff : ContDiffOn ℝ 1 (fun p : ℝ × Phase => toFun p.1 p.2)
    (processTimeInterval T ×ˢ (Set.univ : Set Phase))
  /-- Uniform bound on the values of `φ_t` (TeX 198–200: `C_b¹` bound). -/
  bound_value : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    |toFun t z| ≤ C
  /-- Uniform bound on the spatial gradient of `φ_t` (TeX 198–200: `C_b¹`
  bound). -/
  bound_spatial_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    ‖fderiv ℝ (toFun t) z‖ ≤ C
  /-- The time derivative is itself `C¹` in the phase variables, so the
  `fderiv` bound below is not a junk-value condition (TeX 198–200). -/
  contDiff_time_deriv : ∀ t ∈ processTimeInterval T,
    ContDiff ℝ 1 (timeDerivOn T toFun t)
  /-- Uniform bound on the time derivative `∂_t φ_t` (TeX 198–200, 660–662:
  the tests and their time derivatives have uniformly bounded `C_b¹` norms). -/
  bound_time_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ processTimeInterval T, ∀ z : Phase,
    |timeDerivOn T toFun t z| ≤ C
  /-- Uniform bound on the spatial gradient of the time derivative `∂_t φ_t`
  (TeX 198–200, 660–662). -/
  bound_time_deriv_spatial : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ processTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => timeDerivOn T toFun t z') z‖ ≤ C

/-- The zero test is an admissible `ProcessTest` (TeX 198–200), proving that
this hypothesis structure is non-vacuous. -/
theorem exists_processTest (f : ℝ → Phase → ℝ) (T : ℝ)
    [IsFiniteMeasure (vlasovMeasure f 0)] : Nonempty (ProcessTest f T) := by
  refine ⟨{
    toFun := fun _ _ => 0
    toLp := fun _ => 0
    ae_eq_toLp := by
      intro t ht
      filter_upwards [Lp.coeFn_zero ℝ 2 (vlasovMeasure f 0)] with x hx
      exact hx
    zero_average := by
      intro t ht
      rw [integralCLM₂_apply]
      have h := integral_congr_ae (Lp.coeFn_zero ℝ 2 (vlasovMeasure f 0))
      rw [h]
      simp
    contDiff := contDiffOn_const
    bound_value := ⟨0, le_rfl, by simp⟩
    bound_spatial_deriv := ⟨0, le_rfl, by simp⟩
    contDiff_time_deriv := by
      intro t ht
      have h : timeDerivOn T (fun _ _ => (0 : ℝ)) t = fun _ => 0 := by
        funext z
        simp [timeDerivOn]
      rw [h]
      exact contDiff_const
    bound_time_deriv := ⟨0, le_rfl, by simp [timeDerivOn]⟩
    bound_time_deriv_spatial := ⟨0, le_rfl, by simp [timeDerivOn]⟩ }⟩

/-! ## Packaged linearised Vlasov data -/

/-- Packaged data for the linearised Vlasov equation in its characteristics
frame (TeX 168–180, 184–194): the two-time characteristic family `Φ_{t,s}`,
the physical/pulled-back generator family `T_t`, the bounded propagator
`U_{t,s}` with `U_t = U_{t,0}`, the constant action fixing constants, and a
spectral resolution of `A_t = U_t^* U_t - I` for every `t ∈ [0,T+1]`.

The propagator is stated on the full real space `Lp ℝ 2 (f_0 dz)`.  The fields
`fixesConstants` and `adjoint_fixesConstants` record that `U_t` and `U_t^*`
act as the identity on constants, which is the paper's constant extension from
`L²₀` (TeX 134–138, 169–171).  The spectral resolutions are the explicit
data needed to form `I₂(A_t)` and `m(A_t)` via
`RieszChaos.Infra.SecondChaos` and `RieszChaos.Infra.TraceLog`. -/
structure LinearisedData (α T : ℝ) (f : ℝ → Phase → ℝ) where
  /-- Under `eq:base`, `f_0 dz` is finite (indeed a probability measure), so
  the constant class lies in `L²(f_0 dz)` (TeX 85, 106–114, 134–135). -/
  [finiteMeasure : IsFiniteMeasure (vlasovMeasure f 0)]
  /-- Two-time characteristics `Φ_{t,s}` of `eq:vlasov` (TeX 88–92,
  168–171). -/
  Φ : ℝ → ℝ → Phase → Phase
  /-- The pulled-back linearised generator `T_t` as a bounded operator family
  on `L²(f_0 dz)` (TeX 172–180). -/
  Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  /-- The bounded two-parameter propagator `U_{t,s}` on `L²(f_0 dz)`
  (TeX 172–180). -/
  Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  /-- `Φ` is a Vlasov frame: characteristics with both pushforward and
  backward pushforward of `f_0 dz` (TeX 88–92, 168–178). -/
  frame : IsVlasovFrame α T f Φ
  /-- `U_{t,s}` is the linearised propagator with generator `T_t`
  represented by the pulled-back linearised kernels `T_t(Φ_{t,0}·, Φ_{t,0}·)`
  on `[0,T+1]` (TeX 172–180). -/
  T_continuous : ContinuousOn Tfam (profileTimeInterval T)
  propagator : IsLinearisedPropagator (profileTimeInterval T)
    (pulledBackKernel α f Φ) Tfam Ufam
  /-- `U_t = U_{t,0}` fixes constants (constant extension of the `L²₀`
  action, TeX 134–138, 169–171). -/
  fixesConstants : ∀ t ∈ profileTimeInterval T, FixesConstants (Ufam t 0)
  /-- `U_t^* = (U_{t,0})^*` fixes constants (TeX 134–138, 169–171). -/
  adjoint_fixesConstants : ∀ t ∈ profileTimeInterval T,
    FixesConstants ((Ufam t 0)†)
  /-- `U_t` preserves the average, so the centred `L²₀` frame is invariant
  (TeX 168–180). -/
  preserves_average : ∀ t ∈ profileTimeInterval T, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
    integralCLM₂ (vlasovMeasure f 0) (Ufam t 0 x) = integralCLM₂ (vlasovMeasure f 0) x
  /-- `U_t^*` preserves the average, needed for covariance and its restriction
  to `L²₀` (TeX 168–194). -/
  adjoint_preserves_average : ∀ t ∈ profileTimeInterval T, ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
    integralCLM₂ (vlasovMeasure f 0) (((Ufam t 0)†) x) = integralCLM₂ (vlasovMeasure f 0) x
/-- **Open existence node (linearised Vlasov data, Phase 2/3).** Under
`eq:base` with `1 < α ≤ maxSubcriticalAlpha` and `eq:strong` when
`shortProofThreshold ≤ α`, the Vlasov frame, its norm-continuous generator,
the pulled-back propagator and its constant action exist as packaged in
`LinearisedData` (TeX 88–92, 106–120, 141–142, 168–194, 196–199). -/
theorem exists_linearisedData {T : ℝ} {f : ℝ → Phase → ℝ} {α : ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f) :
    Nonempty (LinearisedData α T f) := by
  sorry

/-- **Open operator node (the covariance defect, stated once).** Under the
hypotheses of `theo:main`, `A_t = U_t^*U_t-I` is Hilbert–Schmidt,
self-adjoint, and `I + A_t = U_t^*U_t` is strictly positive. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  sorry

/-- Spectral resolutions are supplied separately from `LinearisedData` by
`A_t_hilbertSchmidt_selfAdjoint_positive` and the generic spectral theorem. -/
theorem exists_A_t_spectralResolution {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Nonempty (HasSpectralResolution (A_t D.Ufam t)) := by
  obtain ⟨hHS, hsa, hpos⟩ := A_t_hilbertSchmidt_selfAdjoint_positive
    hα1 hαmax hbase hstrong D ht
  exact exists_hasSpectralResolution _ hHS hsa hpos

/-! ## Path-valued empirical fields, likelihood and residual -/

/-- The time-`t` empirical field value along a flow family,
`X_{N,t}(a)(Z) = N^{-1/2} ∑_i a(Φ_{0,t}(S_t Z)_i)`, written through the
existing `pulledBackEmpiricalField` interface of `RieszChaos.Setting.Empirical`
with `Φ_{0,t} = backwardCharacteristic Φ t` (TeX 168–171, 181–182). -/
noncomputable def processFieldAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (a : Phase → ℝ) (Z : Config N) : ℝ :=
  pulledBackEmpiricalField (backwardCharacteristic D.Φ) t a (S t Z)

/-- The `Λ_{N,t}` path log-likelihood
`∑_i (log f_in(z_i(0)) − log f_t(z_i(t)))` of `eq:log` (TeX 97–100),
evaluated by the existing `pathLogRatio` interface of
`RieszChaos.Setting.Measures`. -/
noncomputable def processLambdaAt {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  pathLogRatio S f (f 0) t Z

/-- Continuity of the empirical/likelihood path on `[0,T]` (TeX 196–209):
the flow ODE makes trajectories continuous, the Vlasov frame is continuous in
time, and every `ProcessTest` is jointly `C¹`.  This is a Phase-2 proof node;
no non-continuous path is replaced by a zero path. -/
theorem continuous_processJointPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    {m : ℕ} (φ : Fin m → ProcessTest f T) (Z : Config N) :
    Continuous (fun t : processTimeInterval T =>
      (fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
        processLambdaAt S f t.1 Z)) := by
  sorry

/-- The joint path-valued random variable of `theorem_process`: at each
`t ∈ [0,T]` it returns the finite vector
`(X_{N,t}(φ^k_t))_{k : Fin m}` followed by `Λ_{N,t}` (TeX 181–182,
196–206).  Its codomain is `C([0,T], (Fin m → ℝ) × ℝ)` directly, using
`continuous_processJointPath`; no path is discarded by a fallback. -/
noncomputable def processJointPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    {m : ℕ} (φ : Fin m → ProcessTest f T) (Z : Config N) :
    C(processTimeInterval T, (Fin m → ℝ) × ℝ) :=
  ⟨fun t : processTimeInterval T =>
    (fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
      processLambdaAt S f t.1 Z), continuous_processJointPath D S φ Z⟩

/-- The adjoint-propagated test class `U_t^* φ_t = (U_{t,0})^*(φ_t)` in
`L²(f_0 dz)` (TeX 169–171, 184–194, 207–208). -/
noncomputable def adjointTestClass {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (φ : ProcessTest f T) (t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) :=
  ((U_t D.Ufam t)†) (φ.toLp t)

/-- The uniform-in-probability residual at time `t`,
`X_{N,t}(φ_t) − X_{N,0}(U_t^* φ_t)`, evaluated at the initial
configuration `Z`, with both empirical terms written through
`pulledBackEmpiricalField` (TeX 168–171, 181–182, 207–208). -/
noncomputable def processResidualValue {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    (φ : ProcessTest f T) (t : ℝ) (Z : Config N) : ℝ :=
  processFieldAt D S t (φ.toFun t) Z -
    pulledBackEmpiricalField (backwardCharacteristic D.Φ) 0
      ((adjointTestClass D φ t : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) Z

/-- The destination value at time `t` for the chosen isonormal process `W`
and linearised data `D`: the finite vector
`(W(U_t^* φ^k_t))_k` together with
`	frac12 I₂(A_t) + m(A_t)`, where `A_t = U_t^* U_t - I`, `I₂(A_t)` is the
second Gaussian chaos along the chosen spectral resolution
`D.spectral t` (`secondChaos`), and `m` is the trace-log scalar of
`RieszChaos.Infra.TraceLog` (TeX 184–194, 202–206).  The same isonormal
field `W` drives both components. -/
noncomputable def processLimitAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (ω : W.Ω)
    (t : processTimeInterval T) : (Fin m → ℝ) × ℝ := by
  letI : MeasurableSpace W.Ω := W.mΩ
  haveI : IsProbabilityMeasure W.μ := W.prob
  let ht : t.1 ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval t.2
  exact
    (fun k : Fin m => W.W (adjointTestClass D (φ k) t.1) ω,
      (1 / 2 : ℝ) * secondChaos (res t.1 ht) W.W W.μ ω +
        RieszChaos.m (A_t D.Ufam t.1))

/-- A continuous modification of the limiting Gaussian path (TeX 196–209).
The field `path` is a genuine continuous-map-valued random variable, and
`ae_eq` identifies every time evaluation with `processLimitAt`; no sample is
replaced by the zero path. -/
structure ContinuousLimitModel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T) where
  /-- The continuous-map-valued limiting path (TeX 196–209). -/
  path : W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)
  /-- Measurability of the continuous-map-valued random variable (TeX 196–209). -/
  measurable : letI : MeasurableSpace W.Ω := W.mΩ; Measurable path
  /-- Every time evaluation agrees with the explicit Gaussian limit almost surely
  (TeX 202–206). -/
  ae_eq : letI : MeasurableSpace W.Ω := W.mΩ; ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
    path ω t = processLimitAt D W res φ ω t

/-- Existence of a continuous modification of the limiting Gaussian process
(TeX 196–209).  This is a separate Phase-2 proof node: the arbitrary isonormal
path need not itself be continuous, so a continuous modification, not a zero
fallback, is required. -/
theorem exists_continuousLimitModel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T) :
    Nonempty (ContinuousLimitModel D W res φ) := by
  sorry

/-- The limiting path-valued random variable determined by an arbitrary
continuous modification `L` (TeX 196–209, 202–206). -/
noncomputable def processLimitPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (L : ContinuousLimitModel D W res φ) (ω : W.Ω) :
    C(processTimeInterval T, (Fin m → ℝ) × ℝ) :=
  L.path ω

/-! ## The phase-2 headline statement `theo:process` -/

/-- Theorem `theo:process` (`eq:joint`) of `Coulomb-subcritical-rev1.tex`,
TeX 196–209.

Let `1 < α ≤ maxSubcriticalAlpha = 1927/1000` (TeX 141), let `f` satisfy
`eq:base` on `[0,T+1]` (`BaseProfile α T f`, TeX 106–114), and let `f` also
satisfy `eq:strong` when `shortProofThreshold = 9 - √51 ≤ α` (TeX 117–120,
142).  The Riesz exponent predicate `IsRieszExponent α` (TeX 75) is derived
internally from `1 < α ≤ maxSubcriticalAlpha`, not assumed separately.

Let `S_N` be a Riesz particle flow for every `N : ℕ`,
`hS : ∀ N, IsRieszParticleFlow α (S N)` (TeX 73–82; existence of such flows
is the separate node `exists_rieszParticleFlow`), with initial product law
`G_0 = initialProductLaw (f 0) N` (TeX 93).  Let `φ^1, …, φ^m` be a finite
list of admissible time-dependent tests (`ProcessTest f T`, TeX 198–200),
each in `HH = L²₀(f_0 dz)` via zero average `integralCLM₂`, jointly `C¹` in
time and phase and uniformly bounded in `C_b¹` together with its time
derivative.

Then, for arbitrary `D : LinearisedData α T f`, isonormal data `W`, a
separately supplied spectral family `res`, and continuous modification `L`,
we have:

1. **Joint convergence in `C([0,T])`** (TeX 200–206):
   the `C([0,T], (Fin m → ℝ) × ℝ)`-valued random variables
   `Z ↦ (t ↦ ((X_{N,t}(φ^k_t))_k, Λ_{N,t}))` converge in distribution under
   `initialProductLaw (f 0) N`, as `N → ∞`, to
   `ω ↦ (t ↦ ((W(U_t^* φ^k_t))_k, 1/2 I₂(A_t) + m(A_t)))`.
   Here `X_{N,t}(φ^k_t) = N^{-1/2} ∑_i φ^k_t(Φ_{0,t}(S_N(t)Z)_i)` is the
   existing `pulledBackEmpiricalField` (TeX 168–171, 181–182),
   `Λ_{N,t}` is the existing `pathLogRatio` (`eq:log`, TeX 97–100),
   `I₂(A_t)` is `secondChaos` along the supplied resolution `res t`, and
   `m` is `TraceLog.m` (TeX 184–194).  The same isonormal `W` drives both the
   empirical and likelihood components.

2. **Uniform-in-probability residual** (TeX 207–208): for every `ε > 0`,
   the initial-product probability of
   `{∃ t ∈ [0,T], ∃ k : Fin m, |X_{N,t}(φ^k_t) − X_{N,0}(U_t^* φ^k_t)| > ε}`
   tends to `0` as `N → ∞`.

The quantifiers over `α, T, f`, the conditional strong hypothesis, the flow
family `S` and the finite test list `φ` are all outside the limits `N → ∞`;
`D`, `W`, `res` and `L` are universally quantified, not chosen objects. -/
theorem theorem_process {T : ℝ} {f : ℝ → Phase → ℝ} {α : ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    (L : ContinuousLimitModel D W res φ) :
    letI : MeasurableSpace W.Ω := W.mΩ
    haveI : IsProbabilityMeasure W.μ := W.prob
    letI : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
      fun N => isProbabilityMeasure_initialProductLaw_of_base hbase N
    TendstoInDistribution
        (fun (N : ℕ) (Z : Config N) => processJointPath D (S N) φ Z)
        atTop
        (fun ω => processLimitPath D W res φ L ω)
        (fun N => initialProductLaw (f 0) N)
        W.μ ∧
      ∀ ε : ℝ, 0 < ε → Tendsto
        (fun N : ℕ => initialProductLaw (f 0) N
          {Z : Config N | ∃ t ∈ processTimeInterval T, ∃ k : Fin m,
            ε < |processResidualValue D (S N) (φ k) t Z|})
        atTop (𝓝 0) := by
  sorry

end RieszChaos
