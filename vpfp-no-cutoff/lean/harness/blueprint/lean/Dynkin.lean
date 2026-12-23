import VPFPChaos.Setting.Forward
import VPFPChaos.Setting.Noise
import VPFPChaos.Setting.Sanity
import VPFPChaos.Infra.Entropy.Gibbs
import Mathlib.Probability.Distributions.Exponential

/-! Blueprint statements for DYNKIN.md (all proofs `sorry`). -/

open MeasureTheory ProbabilityTheory CoulombCutoff Filter Topology
open scoped NNReal ENNReal

set_option warn.classDefReducibility false

namespace VPFPChaos.Blueprint

/-! ### D0. Sample space, filtration, stopping times -/

/-- Initial data and marks `u : U`, and the noise paths of `N` particles. -/
abbrev Samp (U : Type*) (N : ℕ) : Type _ := U × (Fin N → C(ℝ≥0, Pos))

/-- The path stopped at time `t`. -/
noncomputable def stopPath (t : ℝ≥0) (w : C(ℝ≥0, Pos)) : C(ℝ≥0, Pos) :=
  ⟨fun s => w (min s t), w.continuous.comp (continuous_id.min continuous_const)⟩

/-- The past at time `t`: initial data and marks, and the stopped noise paths. -/
noncomputable def past {U : Type*} {N : ℕ} (t : ℝ≥0) (p : Samp U N) : Samp U N :=
  (p.1, fun i => stopPath t (p.2 i))

/-- The filtration `ℱ_t = σ(u, w_s : s ≤ t)` (no completion). -/
noncomputable def filt {U : Type*} [MeasurableSpace U] {N : ℕ} (t : ℝ≥0) : MeasurableSpace (Samp U N) :=
  MeasurableSpace.comap (past t) inferInstance

/-- Stopping time: `{ζ ≤ t} ∈ ℱ_t`, with values in `[0,∞]`. -/
def IsStopTime {U : Type*} [MeasurableSpace U] {N : ℕ} (ζ : Samp U N → ℝ≥0∞) : Prop :=
  ∀ t : ℝ≥0, MeasurableSet[filt t] {p | ζ p ≤ (t : ℝ≥0∞)}

/-- The probability space: `ν` (law of initial data and marks) times `W^{⊗N}`. -/
noncomputable abbrev Pr {U : Type*} [MeasurableSpace U] {N : ℕ} (ν : Measure U)
    (W : Measure C(ℝ≥0, Pos)) : Measure (Samp U N) :=
  ν.prod (Measure.pi fun _ : Fin N => W)

/-- The noise increment `w_i(t+h) - w_i(t)` of all particles. -/
def incr {U : Type*} {N : ℕ} (t h : ℝ≥0) (p : Samp U N) : Fin N → Pos :=
  fun i => p.2 i (t + h) - p.2 i t

section space
variable {U : Type*} [MeasurableSpace U] {N : ℕ}

theorem measurable_stopPath (t : ℝ≥0) : Measurable (stopPath t) := by sorry
theorem measurable_past (t : ℝ≥0) : Measurable (past (U := U) (N := N) t) := by sorry
theorem filt_mono {s t : ℝ≥0} (hst : s ≤ t) : filt (U := U) (N := N) s ≤ filt t := by sorry
theorem filt_le (t : ℝ≥0) :
    filt (U := U) (N := N) t ≤ (inferInstance : MeasurableSpace (Samp U N)) := by sorry
theorem measurable_incr (t h : ℝ≥0) : Measurable (incr (U := U) (N := N) t h) := by sorry
theorem measurable_filt_fst (t : ℝ≥0) :
    Measurable[filt (N := N) t] (Prod.fst : Samp U N → U) := by sorry
theorem measurable_filt_noise (t s : ℝ≥0) (hst : s ≤ t) (i : Fin N) :
    Measurable[filt (U := U) t] (fun p : Samp U N => p.2 i s) := by sorry

/-! ### D1. Block independence -/

theorem indepFun_block {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Type*} [Fintype A] {α β : A → Type*} [∀ a, MeasurableSpace (α a)]
    [∀ a, MeasurableSpace (β a)] {f : ∀ a, Ω → α a} {g : ∀ a, Ω → β a}
    (hf : ∀ a, Measurable (f a)) (hg : ∀ a, Measurable (g a))
    (hpair : iIndepFun (fun a ω => (f a ω, g a ω)) P) (hwithin : ∀ a, IndepFun (f a) (g a) P) :
    IndepFun (fun ω a => f a ω) (fun ω a => g a ω) P := by sorry

/-! ### D2. Independence of the future increment from the past -/

theorem indep_incr {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) :
    Indep (filt (U := U) (N := N) t) (MeasurableSpace.comap (incr t h) inferInstance)
      (Pr ν W) := by sorry


/-! ### D3. The law of the increment and its moments -/

/-- The centred Gaussian of covariance `h·I` on `ℝ³`. -/
noncomputable def gaussPos (h : ℝ≥0) : Measure Pos :=
  (stdGaussian Pos).map (fun x => Real.sqrt h • x)

theorem law_incr {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) :
    (Pr (N := N) ν W).map (incr t h) = Measure.pi (fun _ : Fin N => gaussPos h) := by sorry

theorem integral_mul_incr_inner {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) (i : Fin N) (c : Pos) {G : Samp U N → ℝ}
    (hG : Measurable[filt t] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * inner ℝ c (incr t h p i) ∂(Pr ν W) = 0 := by sorry

theorem integral_mul_incr_inner_mul {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (i j : Fin N) (c c' : Pos)
    {G : Samp U N → ℝ} (hG : Measurable[filt t] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (inner ℝ c (incr t h p i) * inner ℝ c' (incr t h p j)) ∂(Pr ν W)
      = (h : ℝ) * (if i = j then inner ℝ c c' else 0) * ∫ p, G p ∂(Pr ν W) := by sorry

theorem integral_norm_incr_rpow {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (i : Fin N) (q : ℝ)
    (hq : 0 ≤ q) :
    ∫ p, ‖incr t h p i‖ ^ q ∂(Pr ν W)
      = (h : ℝ) ^ (q / 2) * ∫ x, ‖x‖ ^ q ∂(stdGaussian Pos) := by sorry

/-! ### D4. Brownian maximal bound (shared with the velocity mesh of the hierarchy) -/

/-- `sup_{a ≤ u ≤ a+h} ‖w u - w a‖`. -/
noncomputable def oscSup (a h : ℝ≥0) (w : C(ℝ≥0, Pos)) : ℝ :=
  ⨆ u : Set.Icc a (a + h), ‖w u - w a‖

theorem measurable_oscSup (a h : ℝ≥0) : Measurable (oscSup a h) := by sorry

theorem wiener_osc_tail {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a h : ℝ≥0) (r : ℝ), 0 < h → 0 < r →
      W {w | r ≤ oscSup a h w} ≤ ENNReal.ofReal (C * Real.exp (-(r ^ 2) / (C * h))) := by sorry

theorem wiener_osc_moment {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (q : ℝ)
    (hq : 1 ≤ q) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ a h : ℝ≥0, ∫ w, oscSup a h w ^ q ∂W ≤ Kq * (h : ℝ) ^ (q / 2) := by sorry

/-! ### D5. Taylor -/

/-- `C^3` test function on `k` particles with bounds `K` on `ψ` and on its derivatives. -/
structure IsC3b {k : ℕ} (ψ : (Fin k → Phase) → ℝ) (K : ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ψ
  bound0 : ∀ z, |ψ z| ≤ K
  bound1 : ∀ z, ‖fderiv ℝ ψ z‖ ≤ K
  bound2 : ∀ z, ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ K
  bound3 : ∀ z, ‖iteratedFDeriv ℝ 3 ψ z‖ ≤ K

/-- Pairs of position and velocity increments, as an element of the configuration space. -/
def lift {k : ℕ} (a b : Fin k → Pos) : Fin k → Phase := fun i => (a i, b i)

theorem taylor2 {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z Δ : Fin k → Phase) :
    |ψ (z + Δ) - ψ z - fderiv ℝ ψ z Δ - (1 / 2) * iteratedFDeriv ℝ 2 ψ z ![Δ, Δ]|
      ≤ K / 6 * ‖Δ‖ ^ 3 := by sorry

/-- The generator of the `k`-particle subsystem with drift `β`:
`∑_i v_i·∇_{x_i}ψ + β_i·∇_{v_i}ψ + σ Δ_{v_i}ψ`. For `k = N`, `β = force I N z` this is
`configGen`. -/
noncomputable def genK {k : ℕ} (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase)
    (β : Fin k → Pos) : ℝ :=
  ∑ i : Fin k,
    (inner ℝ (z i).2 (gradient (fun x => ψ (Function.update z i (x, (z i).2))) (z i).1)
      + inner ℝ (β i)
          (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
      + σ * Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)

theorem genK_eq_configGen (I : Interaction) {N : ℕ} (ψ : Config N → ℝ) (z : Config N) :
    genK I.σ ψ z (force I N z) = configGen I N ψ z := rfl

/-- The quadratic part of the Taylor polynomial is the Laplacian in the velocities. -/
theorem sum_hessian_basis {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (z : Fin k → Phase) :
    ∑ i : Fin k, Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2
      = ∑ i : Fin k, ∑ a : Fin 3,
          iteratedFDeriv ℝ 2 ψ z
            ![lift 0 (Pi.single i (EuclideanSpace.single a 1)),
              lift 0 (Pi.single i (EuclideanSpace.single a 1))] := by sorry


/-! ### D6. Hitting times of closed sets are stopping times -/

theorem isStopTime_hitting {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (Zc : ℝ≥0 → Samp U N → E) (hZ : ∀ t, Measurable[filt t] (Zc t))
    (hcont : ∀ p, Continuous fun t => Zc t p) (S : U → Set E) (hS : ∀ u, IsClosed (S u))
    (hmeas : ∀ z : E, Measurable fun u => Metric.infEDist z (S u)) :
    IsStopTime (fun p : Samp U N => ⨅ (t : ℝ≥0) (_ : Zc t p ∈ S p.1), (t : ℝ≥0∞)) := by sorry

/-! ### D7. Stopped systems -/

/-- `u` (a real time) is strictly before the stopping time. -/
def live (ζ : ℝ≥0∞) (u : ℝ) : Prop := (u.toNNReal : ℝ≥0∞) < ζ

/-- Stopped time `t ∧ ζ`, as a non-negative real. -/
noncomputable def stopT (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 := (min (t : ℝ≥0∞) ζ).toNNReal

open Classical in
/-- A `k`-particle subsystem of an `N`-particle system, frozen at the stopping time `ζ`, with
drift `b` bounded by `C` and velocities bounded by `M` before `ζ`. The drift may depend on all
`N` particles (it is only required to be adapted). -/
structure StoppedSys {k N : ℕ} (hk : k ≤ N) (σ : ℝ) (ν : Measure U) (W : Measure C(ℝ≥0, Pos))
    (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (b : ℝ≥0 → Samp U N → Fin k → Pos) (C M : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  M_nonneg : 0 ≤ M
  stop : IsStopTime ζ
  adapted : ∀ t, Measurable[filt t] (Z t)
  cont : ∀ p, Continuous fun t => Z t p
  frozen : ∀ p (t : ℝ≥0), ζ p ≤ (t : ℝ≥0∞) → Z t p = Z (ζ p).toNNReal p
  b_meas : Measurable fun q : ℝ≥0 × Samp U N => b q.1 q.2
  b_adapted : ∀ t, Measurable[filt t] (b t)
  b_cont : ∀ p (s : ℝ≥0), (s : ℝ≥0∞) < ζ p → ContinuousAt (fun u => b u p) s
  b_bdd : ∀ p (s : ℝ≥0) i, (s : ℝ≥0∞) < ζ p → ‖b s p i‖ ≤ C
  v_bdd : ∀ p (s : ℝ≥0) i, (s : ℝ≥0∞) < ζ p → ‖(Z s p i).2‖ ≤ M
  position : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin k), (Z t p i).1 = (Z 0 p i).1 +
    ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Z u.toNNReal p i).2 else 0)
  velocity : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin k), (Z t p i).2 = (Z 0 p i).2 +
    (∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then b u.toNNReal p i else 0)) +
    Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk i) (stopT (ζ p) t) - p.2 (Fin.castLE hk i) 0)

open Classical in
/-- A killing rate `c ≥ 0` (bounded, progressively measurable) with its stopped integral `A`. -/
structure KillRate {N : ℕ} (ζ : Samp U N → ℝ≥0∞) (c : ℝ≥0 → Samp U N → ℝ) (Cc : ℝ)
    (A : ℝ≥0 → Samp U N → ℝ) : Prop where
  nonneg : ∀ u p, 0 ≤ c u p
  bdd : ∀ u p, c u p ≤ Cc
  meas : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2
  A_def : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
    (if live (ζ p) u then c u.toNNReal p else 0)
  A_adapted : ∀ t, Measurable[filt t] (A t)

/-- Mesh points `t_m = s + m (t - s) / n`. -/
noncomputable def mesh (s t : ℝ≥0) (n m : ℕ) : ℝ≥0 := s + (t - s) * m / n

theorem mesh_zero (s t : ℝ≥0) (n : ℕ) : mesh s t n 0 = s := by sorry
theorem mesh_last (s t : ℝ≥0) {n : ℕ} (hn : 0 < n) (hst : s ≤ t) : mesh s t n n = t := by sorry
theorem mesh_step (s t : ℝ≥0) {n : ℕ} (hn : 0 < n) (hst : s ≤ t) (m : ℕ) :
    mesh s t n (m + 1) = mesh s t n m + (t - s) / n := by sorry

/-- Riemann lemma: for `f` bounded, measurable on `[s,t]` and continuous except at one point,
`∫ f(⌊u⌋_n) du → ∫ f(u) du` as `n → ∞`, where `⌊u⌋_n` is the left mesh point. -/
theorem tendsto_riemann_mesh (s t : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ u, |f u| ≤ B) (u0 : ℝ) (hcont : ∀ u, u ≠ u0 → ContinuousAt f u) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
      ((t - s : ℝ≥0) / n : ℝ) * f (mesh s t n m)) atTop (𝓝 (∫ u in (s : ℝ)..(t : ℝ), f u)) := by
  sorry

/-! ### D8. The one-step estimates -/

section step
variable {k N : ℕ} (hk : k ≤ N) (σ : ℝ) {ψ : (Fin k → Phase) → ℝ}
  (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
  (b : ℝ≥0 → Samp U N → Fin k → Pos)

/-- The Gaussian noise vector of the step `[r, r+h]` for the first `k` particles. -/
noncomputable def noiseVec (r h : ℝ≥0) (p : Samp U N) : Fin k → Pos :=
  fun i => Real.sqrt (2 * σ) • incr r h p (Fin.castLE hk i)

/-- The ideal step polynomial: first order in the frozen drift, second order in the noise. -/
noncomputable def stepPoly (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (β : Fin k → Pos)
    (h : ℝ) (Wn : Fin k → Pos) : ℝ :=
  fderiv ℝ ψ z (lift (fun i => h • (z i).2) (fun i => h • β i + Wn i))
    + (1 / 2) * iteratedFDeriv ℝ 2 ψ z ![lift 0 Wn, lift 0 Wn]

/-- The one-step remainder `ρ_m`: increment of `ψ(Z)` minus the step polynomial on `{t_m < ζ}`. -/
noncomputable def stepRem (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  ψ (Z (mesh s t n (m + 1)) p) - ψ (Z (mesh s t n m) p)
    - (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
        stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s : ℝ≥0) / n : ℝ≥0) : ℝ)
          (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)

/-- Full step: the stopping time is after the end of the step. -/
def fullStep (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : Prop :=
  ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞) < ζ p

/-- Straddling step: the stopping time is inside the step. -/
def stradStep (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : Prop :=
  ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p ∧ ζ p ≤ ((mesh s t n (m + 1) : ℝ≥0) : ℝ≥0∞)

/-- First-order Riemann defect on a full step: `Dψ(Z_m)[(∫(V_u-V_m), ∫(b_u-b_m))]`. -/
noncomputable def riemann1 (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  fderiv ℝ ψ (Z (mesh s t n m) p)
    (lift (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              ((Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2))
          (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              (b u.toNNReal p i - b (mesh s t n m) p i)))

/-- Taylor remainder on a step. -/
noncomputable def remT (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  ψ (Z (mesh s t n m) p + (Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p)) - ψ (Z (mesh s t n m) p)
    - fderiv ℝ ψ (Z (mesh s t n m) p) (Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p)
    - (1 / 2) * iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p,
          Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p]

/-- Quadratic mismatch on a step: the true increment against the pure noise increment. -/
noncomputable def remQ (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  (1 / 2) * (iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p,
          Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p]
    - iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![lift 0 (noiseVec hk σ (mesh s t n m) ((t - s) / n) p),
          lift 0 (noiseVec hk σ (mesh s t n m) ((t - s) / n) p)])

end step

section stepLemmas
open scoped Classical
variable {k N : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ}
  {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}

/-- D8a (exact): the expectation of the step polynomial is `h` times the generator. -/
theorem integral_stepPoly (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (r h : ℝ≥0) {G : Samp U N → ℝ} (hG : Measurable[filt r] G) {B : ℝ}
    (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (if (r : ℝ≥0∞) < ζ p then
        stepPoly ψ (Z r p) (b r p) (h : ℝ) (noiseVec hk σ r h p) else 0) ∂(Pr ν W)
      = (h : ℝ) * ∫ p, G p * (if (r : ℝ≥0∞) < ζ p then genK σ ψ (Z r p) (b r p) else 0)
        ∂(Pr ν W) := by sorry

/-- D8b: on full steps, `ρ = remT + remQ + riemann1` (pathwise algebra). -/
theorem stepRem_eq_of_full (hS : StoppedSys hk σ ν W ζ Z b C M) (s t : ℝ≥0) (n m : ℕ)
    (p : Samp U N) (hfull : fullStep ζ s t n m p)
    (hvel : ∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
      (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
        noiseVec hk σ (mesh s t n m) ((t - s) / n) p i)
    (hpos : ∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
      ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2) :
    stepRem hk σ ζ Z b (ψ := ψ) s t n m p =
      remT (ψ := ψ) Z s t n m p + remQ hk σ (ψ := ψ) Z s t n m p
        + riemann1 (ψ := ψ) Z b s t n m p := by sorry

/-- D8c (probabilistic remainders): the Taylor and quadratic remainders on full steps are
`O(h^{1/2})` in `L¹` in total. The constant depends only on `K, C, M, σ, k, N`. -/
theorem sum_remTQ_le (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (Tm : ℝ≥0) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (s t : ℝ≥0) (n : ℕ), 0 < n → s ≤ t →
      t ≤ Tm →
      ∫ p, ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
          |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0) ∂(Pr ν W)
        ≤ C₁ * (t - s : ℝ≥0) * Real.sqrt ((t - s : ℝ≥0) / n : ℝ≥0) := by sorry

/-- D8d (pathwise Riemann defect): `∑_m |riemann1_m| 1_{full} → 0` for every `p`, and is
bounded by `K (t-s) (2M + 2C)`. -/
theorem sum_riemann1_tendsto (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (s t : ℝ≥0) (p : Samp U N) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
        (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0))
      atTop (𝓝 0) := by sorry

theorem sum_riemann1_le (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (s t : ℝ≥0) (n : ℕ) (p : Samp U N) :
    ∑ m ∈ Finset.range n,
        (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)
      ≤ K * (t - s : ℝ≥0) * (2 * M + 2 * C) := by sorry

/-- D8e (straddling step): at most one step straddles `ζ`; its remainder is bounded by a
function of the oscillation of the noise, which tends to `0` and is integrable. -/
theorem sum_strad_tendsto (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (s t : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ p, ∑ m ∈ Finset.range n,
        (if stradStep ζ s t n m p then |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) ∂(Pr ν W))
      atTop (𝓝 0) := by sorry


end stepLemmas

/-! ### D9. Stopped and killed Dynkin formula -/

section dynkinMain

/-- The generator is affine in the drift. -/
theorem genK_split {k : ℕ} (σ : ℝ) {ψ : (Fin k → Phase) → ℝ} (z : Fin k → Phase)
    (β : Fin k → Pos) :
    genK σ ψ z β = genK σ ψ z 0 + ∑ i : Fin k,
      inner ℝ (β i) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  sorry

variable {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ}
  {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
  {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
  {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M Cc : ℝ}
  {c A : ℝ≥0 → Samp U N → ℝ}

open Classical in
/-- **Mesh Dynkin formula, stopped at `ζ`, with the killing factor `exp(-A)` kept.**
For `G` bounded and `ℱ_s`-measurable,
`E[G (e^{-A_t} ψ(Z_t) - e^{-A_s} ψ(Z_s))]
   = E[G ∫_s^t 1_{u<ζ} e^{-A_u} ((𝓛_{b_u}ψ)(Z_u) - c_u ψ(Z_u)) du]`. -/
theorem dynkin_killed (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp U N → ℝ} (hG : Measurable[filt s] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W)
        - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W)
      = ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
          (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)) ∂(Pr ν W) := by sorry

open Classical in
/-- **Surviving mass inequality** (`ψ ≥ 0`): the killed expectation on `{t < ζ}` increases at most by
the integral of the generator on `{u < ζ}`. -/
theorem dynkin_surviving (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * ψ (Z t p) else 0) ∂(Pr ν W)
      ≤ ∫ p, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * ψ (Z s p) else 0) ∂(Pr ν W)
        + ∫ p, (∫ u in (s : ℝ)..(t : ℝ),
          (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)) ∂(Pr ν W) := by sorry

/-- The unnormalised law at time `t` of the first `k` particles, killed at rate `c` and stopped
at `ζ` (the measure with density `g_k(t)` of the paper, once the clock is averaged out). -/
noncomputable def survMeasure (ν : Measure U) (W : Measure C(ℝ≥0, Pos)) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (A : ℝ≥0 → Samp U N → ℝ) (t : ℝ≥0) :
    Measure (Fin k → Phase) :=
  ((Pr ν W).withDensity fun p =>
      ENNReal.ofReal (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) else 0)).map (Z t)

open Classical in
theorem integral_survMeasure (t : ℝ≥0) (hZ : Measurable (Z t)) (hζ : Measurable ζ)
    (hA : Measurable (A t)) {f : (Fin k → Phase) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ z, |f z| ≤ B) :
    ∫ z, f z ∂(survMeasure ν W ζ Z A t)
      = ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * f (Z t p) else 0) ∂(Pr ν W) := by
  sorry

open Classical in
/-- **The inequality used for `eq:marginal`/`eq:test`.** Write `b = b⁰(Z) + ext`, `c ≥ c'(Z)`
(for `W_N ≥ W_k`). For `ψ ≥ 0` and `s ≤ t`:
`∫ψ dμ_t ≤ ∫ψ dμ_s + ∫_s^t [ ∫ (𝓛⁰ψ - c'ψ) dμ_u + E[1_{u<ζ} e^{-A_u} ∑_i ext_i·∇_{v_i}ψ(Z_u)] ] du`.
Here the drift enters only through its `ext` part, left as an expectation (it is converted to the
flux `J_{i,k}` in HIERARCHY by exchangeability). -/
theorem dynkin_marginal (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t)
    (b0 : (Fin k → Phase) → Fin k → Pos) (hb0 : Measurable b0)
    (hb0b : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → ∀ i, ‖b0 (Z u p) i‖ ≤ C)
    (c' : (Fin k → Phase) → ℝ) (hc'm : Measurable c') (hc'0 : ∀ z, 0 ≤ c' z)
    (hc' : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → c' (Z u p) ≤ c u p) :
    ∫ z, ψ z ∂(survMeasure ν W ζ Z A t) ≤ ∫ z, ψ z ∂(survMeasure ν W ζ Z A s)
      + ∫ u in (s : ℝ)..(t : ℝ),
        ((∫ z, (genK σ ψ z (b0 z) - c' z * ψ z) ∂(survMeasure ν W ζ Z A u.toNNReal))
          + ∫ p, (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
              ∑ i : Fin k, inner ℝ (b u.toNNReal p i - b0 (Z u.toNNReal p) i)
                (gradient (fun v => ψ (Function.update (Z u.toNNReal p) i
                  ((Z u.toNNReal p i).1, v))) (Z u.toNNReal p i).2) else 0) ∂(Pr ν W)) := by
  sorry

/-! ### D10. The exponential clock -/

open Classical in
/-- **Clock lemma.** Let `e ~ Exp(1)` be a mark independent of everything else. If `Ψ` and the
integrated rate `a` do not depend on `e`, then `E[Ψ 1_{a_t < e}] = E[Ψ e^{-a_t}]`. -/
theorem clock_survival {U' : Type*} [MeasurableSpace U'] {ν' : Measure U'}
    [IsProbabilityMeasure ν'] (hW : IsWienerMeasure W) (a : Samp U' N → ℝ)
    (ha : Measurable a) (ha0 : ∀ p, 0 ≤ a p) (Ψ : Samp U' N → ℝ) (hΨ : Measurable Ψ) {B : ℝ}
    (hB : ∀ p, |Ψ p| ≤ B) :
    ∫ q : Samp (U' × ℝ) N, Ψ (q.1.1, q.2) * (if a (q.1.1, q.2) < q.1.2 then 1 else 0)
        ∂(Pr (N := N) (ν'.prod (expMeasure 1)) W)
      = ∫ p : Samp U' N, Ψ p * Real.exp (-a p) ∂(Pr ν' W) := by sorry

/-! ### D11. Interface with the particle ODE (to be provided by `Infra/ODE`) -/

/-- A regularised kernel: smooth, bounded, globally Lipschitz, periodic, equal to `K` at distance
`≥ ρ` from the singular set. -/
structure RegKernel (I : Interaction) (ρ : ℝ) (Kt : Pos → Pos) : Prop where
  lip : ∃ L : ℝ≥0, LipschitzWith L Kt
  bdd : ∃ B : ℝ, ∀ x, ‖Kt x‖ ≤ B
  eq_off : ∀ x, (∀ y ∈ I.geom.periods, ρ ≤ ‖x - y‖) → Kt x = I.K x
  periodic : ∀ y ∈ I.geom.periods, ∀ x, Kt (x + y) = Kt x

theorem exists_regKernel (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Kt : Pos → Pos, RegKernel I ρ Kt := by sorry

/-- The force with the regularised kernel. -/
noncomputable def forceReg (Kt : Pos → Pos) (N : ℕ) (z : Config N) (i : Fin N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, Kt ((z i).1 - (z j).1)

/-- The globally defined solution of the regularised system, as a process on `Samp U N`. -/
structure IsRegProcess (Kt : Pos → Pos) (z0 : U → Config N) (σ : ℝ) (ν : Measure U)
    (W : Measure C(ℝ≥0, Pos)) (Zr : ℝ≥0 → Samp U N → Config N) : Prop where
  cont : ∀ p, Continuous fun t => Zr t p
  adapted : ∀ t, Measurable[filt t] (Zr t)
  start : ∀ p, Zr 0 p = z0 p.1
  position : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin N), (Zr t p i).1 = (Zr 0 p i).1 +
    ∫ u in (0 : ℝ)..(t : ℝ), (Zr u.toNNReal p i).2
  velocity : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin N), (Zr t p i).2 = (Zr 0 p i).2 +
    (∫ u in (0 : ℝ)..(t : ℝ), forceReg Kt N (Zr u.toNNReal p) i) +
    Real.sqrt (2 * σ) • (p.2 i t - p.2 i 0)

/-- O1: existence of the regularised process (Lipschitz ODE, global in time; measurability and
adaptedness from continuous dependence on `(z0, w)` and causality). -/
theorem exists_regProcess (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (z0 : U → Config N) (hz0 : Measurable z0) :
    ∃ Zr, IsRegProcess Kt z0 I.σ ν W Zr := by sorry

/-- `z` is `ρ`-separated: all pairwise distances (modulo the lattice) exceed `ρ`. -/
def IsSep (I : Interaction) (ρ : ℝ) {N : ℕ} (z : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → ∀ y ∈ I.geom.periods, ρ < ‖(z i).1 - (z j).1 - y‖

/-- O3: while the regularised process is `ρ`-separated it is the singular solution, and the
lifetime is longer. -/
theorem regProcess_eq_solOf (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) {z0 : U → Config N} {Zr : ℝ≥0 → Samp U N → Config N}
    (hZ : IsRegProcess Kt z0 I.σ ν W Zr) :
    ∀ᵐ p ∂(Pr ν W), ∀ T : ℝ≥0, (∀ t ≤ T, IsSep I ρ (Zr t p)) →
      ((T : ℝ≥0∞) < lifetime I p.2 (z0 p.1) ∧
        ∀ (h : (T : ℝ≥0∞) < lifetime I p.2 (z0 p.1)) (t : ℝ≥0), t ≤ T →
          solOf I h t = Zr t p) := by sorry

open Classical in
/-- **Glue.** The first `k` particles of a regularised process, frozen at a stopping time `ζ`
that is at most the first time the process is no longer `ρ`-separated, form a `StoppedSys` with
`b = forceReg` (which equals the true force before `ζ`), bounded by `C` (a function of `ρ`, `N`,
`I`), velocities bounded by `M`. -/
theorem stoppedSys_of_regProcess (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos}
    (hK : RegKernel I ρ Kt) {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) {z0 : U → Config N} {Zr : ℝ≥0 → Samp U N → Config N}
    (hZ : IsRegProcess Kt z0 I.σ ν W Zr) (hk : k ≤ N) (ζ : Samp U N → ℝ≥0∞)
    (hstop : IsStopTime ζ)
    (hsep : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < ζ p → IsSep I ρ (Zr t p))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < ζ p → ∀ i, ‖(Zr t p i).2‖ ≤ M) :
    ∃ C : ℝ, StoppedSys hk I.σ ν W ζ
      (fun t p i => Zr (stopT (ζ p) t) p (Fin.castLE hk i))
      (fun t p i => if (t : ℝ≥0∞) < ζ p then forceReg Kt N (Zr t p) (Fin.castLE hk i) else 0)
      C M := by sorry

end dynkinMain
end space
end VPFPChaos.Blueprint
