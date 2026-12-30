module
public import RieszChaos.Estimates.Micro
public import RieszChaos.ProofsB.VarSup.ProcessFinal
public import RieszChaos.Main.ProcessData
public import RieszChaos.Main.CovarianceDefect
public import RieszChaos.Main.FieldPath
public import RieszChaos.ProofsB.AdjointRepDefs
public import RieszChaos.ProofsB.AdjointRep
public import RieszChaos.ProofsB.CovarianceModulus.CovarianceModulus
public import RieszChaos.ProofsB.I1TraceLog.TraceLogModulus

public import RieszChaos.Setting.ProfileDefs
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
test encoding, universally quantified linearised and isonormal data, and the
auxiliary existence nodes in `ProcessData`.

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
* Empirical and likelihood paths are continuous on collision-free
  configurations by `continuous_processJointPath`. The path-valued variable
  uses the zero continuous map on the collision set, which is null under the
  initial product law. The limiting Gaussian path uses `ContinuousLimitModel`:
  a genuine continuous modification with almost-everywhere equality to
  `processLimitAt`, supplied by `exists_continuousLimitModel`.
* The propagator `U_{t,s}` is kept on the full real space `Lp ℝ 2 (f_0 dz)`
  rather than being artificially restricted to `L²₀`; the fields
  `fixesConstants` and `adjoint_fixesConstants` record the constant extension
  (TeX 134–138, 169–171), and the zero-average requirement is imposed on the
  test representatives via `ProcessTest.zero_average` (`integralCLM₂`).
  Consequently `A_t = U_t^* U_t - I` kills constants and `U_t^* φ_t` has zero
  average, matching the paper's `L²₀` frame.

The remaining open nodes here are `theorem_process`,
`exists_adjointRepresentative` and `exists_continuousLimitModel`;
`exists_linearisedData` is in `ProcessData`. The collision-nullity and path
continuity lemmas are proved, all definitions are total and non-placeholder,
and `ProcessTest` has a zero witness.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos

/-! ## Path-valued empirical fields, likelihood and residual -/

/-- Continuity of the likelihood path on `[0,T]`, using the joint `C¹`
log-density of a positive `BaseProfile`. -/
theorem continuousOn_processLambdaAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    (hS : IsRieszParticleFlow α S) {Z : Config N} (hZ : IsCollisionFree Z) :
    ContinuousOn (fun t : ℝ => processLambdaAt S f t Z) (processTimeInterval T) := by
  have hlog : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Real.log (f p.1 p.2))
      ((processTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
    apply ContDiffOn.log (hbase.classical.contDiffOn.mono
      (Set.prod_mono_left (Set.Icc_subset_Icc (by linarith [hbase.hT]) (by linarith))))
    intro p hp
    exact ne_of_gt (hbase.positive p.1
      (mem_profileTimeInterval_of_mem_processTimeInterval hp.1) p.2)
  have hScont : ContinuousOn (fun t : ℝ => S t Z) (processTimeInterval T) := by
    intro t ht
    exact (hS.deriv t Z hZ).continuousAt.continuousWithinAt
  have hterm : ∀ i : Fin N, ContinuousOn (fun t : ℝ => Real.log (f t ((S t Z) i)))
      (processTimeInterval T) := by
    intro i
    apply hlog.continuousOn.comp (continuousOn_id.prodMk
      ((continuous_apply i).comp_continuousOn hScont))
    intro t ht
    exact ⟨ht, Set.mem_univ _⟩
  unfold processLambdaAt pathLogRatio
  have hfun : (fun t : ℝ => ∑ i : Fin N,
      (Real.log (f 0 (Z i)) - Real.log (f t ((S t Z) i)))) =
      ∑ i : Fin N, (fun t : ℝ => Real.log (f 0 (Z i)) - Real.log (f t ((S t Z) i))) := by
    funext t
    simp only [Finset.sum_apply]
  rw [hfun]
  exact Finset.sum_induction
    (fun i : Fin N => fun t : ℝ => Real.log (f 0 (Z i)) - Real.log (f t ((S t Z) i)))
    (fun f : ℝ → ℝ => ContinuousOn f (processTimeInterval T))
    (fun f g hf hg => hf.add hg) continuousOn_const (fun i hi =>
      continuousOn_const.sub (hterm i))

/-- Continuity of the joint empirical/likelihood path on `[0,T]`: the
collision-free trajectory is differentiable, the Vlasov frame is jointly
`C¹`, and every `ProcessTest` is jointly `C¹`. -/
theorem continuous_processJointPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) {Z : Config N} (hZ : IsCollisionFree Z) :
    Continuous (fun t : processTimeInterval T =>
      (fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
        processLambdaAt S f t.1 Z)) := by
  let g : ℝ → (Fin m → ℝ) × ℝ := fun t =>
    (fun k : Fin m => processFieldAt D S t ((φ k).toFun t) Z,
      processLambdaAt S f t Z)
  change Continuous (Set.domRestrict (processTimeInterval T) g)
  apply continuousOn_iff_continuous_domRestrict.mp
  apply ContinuousOn.prodMk
  · apply continuousOn_pi'
    intro k
    exact continuousOn_processFieldAt hbase.hT D S hS (φ k) hZ
  · exact continuousOn_processLambdaAt hbase S hS hZ

/-- The joint path-valued random variable of `theorem_process`, with a zero
continuous default on the collision set. -/
noncomputable def processJointPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (_hbase : BaseProfile α T f) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (_hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) (Z : Config N) :
    C(processTimeInterval T, (Fin m → ℝ) × ℝ) := by
  classical
  exact if hZ : IsCollisionFree Z then
    if h : Continuous (fun t : processTimeInterval T =>
        (fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
          processLambdaAt S f t.1 Z)) then
      ⟨fun t : processTimeInterval T =>
        (fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
          processLambdaAt S f t.1 Z), h⟩
    else 0
  else 0

/-- On collision-free configurations the joint path has the explicit value
proved continuous by `continuous_processJointPath`. -/
theorem processJointPath_eq_of_collisionFree {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) {Z : Config N} (hZ : IsCollisionFree Z) :
    processJointPath hbase D S hS φ Z = ⟨fun t : processTimeInterval T =>
      (fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
        processLambdaAt S f t.1 Z), continuous_processJointPath hbase D S hS φ hZ⟩ := by
  classical simp [processJointPath, hZ, continuous_processJointPath hbase D S hS φ hZ]

/-- On the collision set the joint path is the zero default. -/
theorem processJointPath_of_mem_collisionSet {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) {Z : Config N}
    (hZ : Z ∈ collisionSet N) : processJointPath hbase D S hS φ Z = 0 := by
  have hnot : ¬ IsCollisionFree Z := fun hfree =>
    (isCollisionFree_iff_not_mem_collisionSet Z).mp hfree hZ
  classical simp [processJointPath, hnot]
/-- **Open existence node (continuous adjoint representative).** Under the
hypotheses of `theo:main`, the adjoint integral equation gives a jointly
continuous bounded representative of `U_t^*φ_t`. -/
theorem exists_adjointRepresentative {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (φ : ProcessTest f T) :
    Nonempty (AdjointRepresentative D φ) :=
  ProofsB.exists_adjointRepresentative_proof hα1 hαmax hbase hstrong D φ

/-- The uniform-in-probability residual at time `t`, evaluated with an
explicit jointly continuous adjoint representative (TeX 207–208). -/
noncomputable def processResidualValue {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    (φ : ProcessTest f T) (ψ : AdjointRepresentative D φ) (t : ℝ) (Z : Config N) : ℝ :=
  processFieldAt D S t (φ.toFun t) Z -
    pulledBackEmpiricalField (backwardCharacteristic D.Φ) 0 (ψ.ψ t) Z

/-- The destination value at time `t` for the chosen isonormal process `W`
and linearised data `D`: the finite vector
`(W(U_t^* φ^k_t))_k` together with
`	frac12 I₂(A_t) + m(A_t)`, where `A_t = U_t^* U_t - I`, `I₂(A_t)` is the
second Gaussian chaos along the chosen spectral resolution
`res t` (`secondChaos`), and `m` is the trace-log scalar of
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
  have hmod : I1.CovarianceDefectHSModulus D := by
    obtain ⟨C, hC0, hC⟩ := ProofsB.covarianceDefect_modulus_rpow hα1 hαmax hbase D
    refine ⟨C, hC0, fun s t hs ht => ?_⟩
    obtain ⟨h, hbound⟩ := hC s hs t ht
    exact ⟨h, hbound⟩
  obtain ⟨L⟩ := I1.exists_continuousLimitModel_of_HS_modulus hα1 hαmax hbase D W res φ hmod
  refine ⟨{ path := L.path, measurable := L.measurable, ae_eq := ?_ }⟩
  intro t
  filter_upwards [L.ae_eq t] with ω hω
  exact hω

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
    (L : ContinuousLimitModel D W res φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    letI : MeasurableSpace W.Ω := W.mΩ
    haveI : IsProbabilityMeasure W.μ := W.prob
    letI : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
      fun N => isProbabilityMeasure_initialProductLaw_of_base hbase N
    TendstoInDistribution
        (fun (N : ℕ) (Z : Config N) => processJointPath hbase D (S N) (hS N) φ Z)
        atTop
        (fun ω => processLimitPath D W res φ L ω)
        (fun N => initialProductLaw (f 0) N)
        W.μ ∧
      ∀ ε : ℝ, 0 < ε → Tendsto
        (fun N : ℕ => initialProductLaw (f 0) N
          {Z : Config N | ∃ t ∈ processTimeInterval T, ∃ k : Fin m,
            ε < |processResidualValue D (S N) (φ k) (ψ k) t Z|})
        atTop (𝓝 0) := by
  let P : ProofsB.VarSupExperiment hbase := ⟨S,hS,D,W,res⟩
  let X := fun (n : ℕ) (z : Config n) => processJointPath hbase D (S n) (hS n) φ z
  let Y := fun ω => processLimitPath D W res φ L ω
  have hx : ProofsB.VarSupProcessSample P φ X := by
    intro n z
    constructor
    · intro hz t
      unfold X
      rw [processJointPath_eq_of_collisionFree hbase D (S n) (hS n) φ hz]
      rfl
    · exact processJointPath_of_mem_collisionSet hbase D (S n) (hS n) φ
  have hy : ProofsB.VarSupProcessValues P φ Y := L.ae_eq
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  exact ProofsB.varSup_process_final P hx hy L.measurable (ψ := ψ) hα1 hαmax hχ
    (lemma_micro_subcritical hα1 hαmax hbase hstrong χ hχ S hS)

end RieszChaos
