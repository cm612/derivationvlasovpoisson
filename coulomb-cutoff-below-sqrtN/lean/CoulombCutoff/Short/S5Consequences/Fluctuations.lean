module

public import CoulombCutoff.Short.S5Consequences.FluctIdentity
public import CoulombCutoff.Short.S5Consequences.FluctIncrement
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import CoulombCutoff.Short.S5Consequences.Transfer
public import CoulombCutoff.Short.S2Log.FixedTime
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Remark 7: fluctuations, finite-dimensional central limit theorem

Realises Remark 7 "Fluctuations" of rev4 (L796-831, R4.5.3; node A.S5.11): with
`𝒵_N(s) = N^{-1/2} ∑_i (δ_{Z_i(s)} - μ_s)` and, for `t ∈ [0, T]` and `φ ∈ C_c^∞(ℝ⁶)`, `b` the
solution of the adjoint linearised equation (`IsAdjointSolution`, A.S5.9) with `b_t = φ`,
`⟨𝒵_N(t), φ⟩` converges jointly for finitely many `(t_k, φ_k)` to a centred Gaussian vector with
covariance `Cov_{μ_0}(b_0^k, b_0^l)`.

Lean form (`FluctuationStatement`, `fluctuation_clt_holds`): for every sequence of particle
flows `Φ N` (`N ≥ 2`) and every `m`, `t : Fin m → [0, T]`, test functions `φ_k` (smooth, compactly
supported) and adjoint solutions `b_k` (bounded in `C²`), the law of the random vector
`(⟨𝒵_N(t_k), φ_k⟩)_{k<m}` under `initialLaw` converges weakly to
`multivariateGaussian 0 S`, `S_{kl} = cov[b_k(0), b_l(0); μ_0]` (Mathlib's
`ProbabilityTheory.multivariateGaussian` on `EuclideanSpace ℝ (Fin m)`, mean `0`).
"Convergence of the law" is the definition of weak convergence: for every bounded continuous
`g : ℝ^m → ℝ`, `∫ g(vector) d initialLaw → ∫ g d Gaussian` (written with the integral of the
composition, so that no measurability claim enters the statement; this is equivalent to
`Tendsto` in `ProbabilityMeasure` for the pushforward, by `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`).
Differs from the paper: (i) the times `t_k` may differ (the paper fixes `t`; the covariance
formula is the same, by the same proof); (ii) the adjoint solutions are hypotheses (existence in
the class is `adjoint_solution_C2b`, A.S5.9; uniqueness is not needed); (iii) `ω ∈ {±1}`,
`T > 0`, constants only through the hypotheses (there is no constant in the conclusion);
(iv) the `H^{-r}` path-space convergence is Stage B (D13), see `FluctuationsPath.lean`.
Proof route (paper): A.S5.10 gives `d/ds ⟨𝒵_N(s), b_s⟩ = -N^{-1/2} 𝓡 + O(·)`, Proposition 3 (A.S2.8)
and transfer (A.S5.1, with `A` large) give `⟨𝒵_N(t), φ⟩ = ⟨𝒵_N(0), b_0⟩ + O_ℙ(p/√N)`, and the
ordinary multidimensional central limit theorem (B.I7.5; `p = o(√N)`) applies to the i.i.d. sum
`⟨𝒵_N(0), b_0⟩`.

Proof (DECOMPOSE, harness/notes/A.S5.9-11.md; orchestrator decision: Mathlib's multivariate CLT
`tendstoInDistribution_inv_sqrt_smul_sum_sub` instead of B.I7.5): all `N` are put on the sample
space `ℕ → Phase` with `sampleLaw = f_in^{⊗ℕ}` (`map_firstN_sampleLaw`); the initial vector
`(⟨𝒵_N(0), b_k(0)⟩)_k` converges in distribution to the Gaussian (`clt_initialFluctVector`);
the difference with the fluctuation vector tends to `0` in probability
(`sampleFluctVector_sub_tendstoInMeasure`, from `fluct_increment_tendsto` and `b_k(t_k) = φ_k`);
Slutsky (`tendstoInDistribution_of_tendstoInMeasure_sub`) and
`tendstoInDistribution_iff_forall_integral_rclike_tendsto` conclude.

Main declarations: `fluctVector`, `fluctCovMatrix`, `FluctuationStatement`,
`fluctCovMatrix_posSemidef`, `fluctuation_clt_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- The random vector `(⟨𝒵_N(t_k), φ_k⟩)_{k<m}` of fluctuation pairings, as a point of
`EuclideanSpace ℝ (Fin m)`, evaluated at the configuration `Z₀` at time `0` along the flow `Φ`
(A.S5.11). -/
noncomputable def fluctVector (f : ℝ → Phase → ℝ) {N m : ℕ} (Φ : ℝ → Config N → Config N)
    (t : Fin m → ℝ) (φ : Fin m → Phase → ℝ) (Z₀ : Config N) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k => fluctPairing f (φ k) (t k) (Φ (t k) Z₀))

/-- The limit covariance matrix `S_{kl} = Cov_{μ_0}(b_k(0), b_l(0))` (A.S5.11). -/
noncomputable def fluctCovMatrix (f : ℝ → Phase → ℝ) {m : ℕ} (b : Fin m → ℝ → Phase → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun k l => cov[b k 0, b l 0; vlasovMeasure f 0]

/-- The matrix `S` is a covariance matrix, hence positive semidefinite (so that the Gaussian is
not the junk `Measure.dirac`; A.S5.11). -/
theorem fluctCovMatrix_posSemidef {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} (hf0 : f 0 = fin) {m : ℕ} (b : Fin m → ℝ → Phase → ℝ)
    (hb : ∀ k, Continuous (b k 0)) (hbd : ∀ k, ∃ Λ : ℝ, ∀ z, ‖b k 0 z‖ ≤ Λ) :
    (fluctCovMatrix f b).PosSemidef := by
  set μ := vlasovMeasure f 0 with hμ
  have hμf : IsFiniteMeasure μ := by
    have : μ = initialMeasure fin := by rw [hμ]; unfold vlasovMeasure initialMeasure; rw [hf0]
    rw [this]
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfin.integrable
        (Filter.Eventually.of_forall fun z => (hfin.pos z).le), hfin.integral_eq_one]
    simp
  have hX : ∀ k, MemLp (b k 0) 2 μ := by
    intro k
    obtain ⟨Λ, hΛ⟩ := hbd k
    exact MemLp.of_bound (hb k).aestronglyMeasurable Λ (ae_of_all _ hΛ)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext k l
    simp [Matrix.conjTranspose_apply, fluctCovMatrix, covariance_comm]
  · have h := covarianceBilin_self_nonneg (μ := μ.map (fun ω ↦ WithLp.toLp 2 (fun k => b k 0 ω)))
      (WithLp.toLp 2 x)
    rw [covarianceBilin_apply_pi hX] at h
    convert h using 1
    simp only [dotProduct, Matrix.mulVec, fluctCovMatrix, Finset.mul_sum, star_trivial]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **Remark 7** (rev4 L796-831; R4.5.3; A.S5.11): finite-dimensional convergence of the
fluctuation pairings to a centred Gaussian with covariance `Cov_{μ_0}(b_0, b'_0)`. -/
def FluctuationStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N,
        (∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) →
        ∀ m : ℕ, ∀ t : Fin m → ℝ, (∀ k, t k ∈ Set.Icc (0 : ℝ) T) →
        ∀ φ : Fin m → Phase → ℝ, (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ k) ∧ HasCompactSupport (φ k)) →
        ∀ b : Fin m → ℝ → Phase → ℝ,
          (∀ k, IsAdjointSolution ω f T (t k) (φ k) (b k)) →
          (∀ k, ∃ Λ : ℝ, AdjointC2b T Λ (b k)) →
          ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ,
            Tendsto (fun N : ℕ => ∫ Z₀, g (fluctVector f (Φ N) t φ Z₀) ∂(initialLaw fin N))
              atTop (𝓝 (∫ y, g y ∂(multivariateGaussian 0 (fluctCovMatrix f b))))

/-- The one-particle initial measure of a short datum is a probability measure. -/
lemma initialMeasure_isProbability {c M B : ℝ} {fin : Phase → ℝ}
    (h : IsShortDatum c M B fin) : IsProbabilityMeasure (initialMeasure fin) := by
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable
      (Filter.Eventually.of_forall fun z => (h.pos z).le), h.integral_eq_one]
  simp

/-- The sample space `ℕ → Phase` with the i.i.d. law `f_in^{⊗ℕ}`: puts every `N` on one
probability space, as Mathlib's CLT and Slutsky lemmas require (A.S5.11 helper). -/
noncomputable def sampleLaw (fin : Phase → ℝ) : Measure (ℕ → Phase) :=
  Measure.infinitePi (fun _ : ℕ => initialMeasure fin)

instance sampleLaw.instIsProbabilityMeasure (fin : Phase → ℝ)
    [IsProbabilityMeasure (initialMeasure fin)] : IsProbabilityMeasure (sampleLaw fin) := by
  unfold sampleLaw; infer_instance

/-- The first `N` points of a sample, as a configuration (A.S5.11 helper). -/
def firstN (N : ℕ) (x : ℕ → Phase) : Config N := fun i => x i

/-- The vector `(⟨𝒵_N(0), b_k(0)⟩)_{k<m}` on the sample space (A.S5.11 helper). -/
noncomputable def initialFluctVector (f : ℝ → Phase → ℝ) {m : ℕ} (b : Fin m → ℝ → Phase → ℝ)
    (N : ℕ) (x : ℕ → Phase) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k => fluctPairing f (b k 0) 0 (firstN N x))

/-- The fluctuation vector on the sample space, replaced by `initialFluctVector` for `N < 2`
(where `Φ N` is unconstrained) so that it is measurable for every `N` (A.S5.11 helper). -/
noncomputable def sampleFluctVector (f : ℝ → Phase → ℝ) {m : ℕ}
    (Φ : (N : ℕ) → ℝ → Config N → Config N) (t : Fin m → ℝ) (φ : Fin m → Phase → ℝ)
    (b : Fin m → ℝ → Phase → ℝ) (N : ℕ) (x : ℕ → Phase) : EuclideanSpace ℝ (Fin m) :=
  if 2 ≤ N then fluctVector f (Φ N) t φ (firstN N x) else initialFluctVector f b N x

/-- A.S5.11 piece: the first `N` coordinates of an `f_in^{⊗ℕ}` sample have law
`initialLaw fin N` (`Measure.pi_eq` on boxes and `Measure.infinitePi_pi`, or
`Measure.infinitePi_map_restrict` transported along `Fin N ≃ range N`). -/
theorem map_firstN_sampleLaw {fin : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fin)]
    (N : ℕ) : (sampleLaw fin).map (firstN N) = initialLaw fin N := by
  sorry

/-- A.S5.11 piece (ordinary multidimensional CLT, rev4 L827): `(⟨𝒵_N(0), b_k(0)⟩)_k` converges
in distribution to `multivariateGaussian 0 S`, `S_{kl} = Cov_{μ_0}(b_k(0), b_l(0))`.
Mathlib's `tendstoInDistribution_inv_sqrt_smul_sum_sub` with `X n x = (b_k(0)(x n))_k`:
independence `iIndepFun_infinitePi`, identical laws `Measure.infinitePi_map_eval`, `MemLp` from
boundedness, `hcov` by definition of `fluctCovMatrix` (`μ_0 = initialMeasure fin`), `Y = id`
(`HasLaw.id`); then `√N⁻¹ = N^{-1/2}`, `∑_{k ∈ range N} = ∑_{i : Fin N}`
(`Fin.sum_univ_eq_sum_range`) and `P[X 0] = (∫ b_k(0) dμ_0)_k`. -/
theorem clt_initialFluctVector {fin : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fin)]
    {f : ℝ → Phase → ℝ} (h0 : f 0 = fin) {T : ℝ} (hT : 0 < T) {m : ℕ}
    {b : Fin m → ℝ → Phase → ℝ} (hb : ∀ k, ∃ Λ : ℝ, AdjointC2b T Λ (b k)) :
    TendstoInDistribution (initialFluctVector f b) atTop id (fun _ => sampleLaw fin)
      (multivariateGaussian 0 (fluctCovMatrix f b)) := by
  sorry

/-- A.S5.11 piece (rev4 L823-826): `sampleFluctVector - initialFluctVector → 0` in probability.
Coordinatewise for `N ≥ 2`: `φ_k = b_k(t_k)` (terminal condition) turns coordinate `k` into
`N^{-1/2}(fluctSum b_k (t_k) (Φ_{t_k} Z₀) - fluctSum b_k 0 Z₀)`, which tends to `0` in
probability by `fluct_increment_tendsto`; transport the events with `map_firstN_sampleLaw`
and bound the Euclidean norm by the sum of the coordinates (finite union). -/
theorem sampleFluctVector_sub_tendstoInMeasure {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {c : ℝ} (hc : 0 < c) {M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    [IsProbabilityMeasure (initialMeasure fin)] {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {Φ : (N : ℕ) → ℝ → Config N → Config N}
    (hΦ : ∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) {m : ℕ}
    {t : Fin m → ℝ} (ht : ∀ k, t k ∈ Set.Icc (0 : ℝ) T) {φ : Fin m → Phase → ℝ}
    {b : Fin m → ℝ → Phase → ℝ} (hb : ∀ k, IsAdjointSolution ω f T (t k) (φ k) (b k))
    (hbΛ : ∀ k, ∃ Λ : ℝ, AdjointC2b T Λ (b k)) :
    TendstoInMeasure (sampleLaw fin) (sampleFluctVector f Φ t φ b - initialFluctVector f b)
      atTop 0 := by
  sorry

/-- A.S5.11 piece: the sample fluctuation vectors are measurable (`continuous_particleFlow`,
continuity of `φ_k` and `b_k(0)`, measurability of `firstN`). -/
theorem aemeasurable_sampleFluctVector {ω : ℝ} {T : ℝ} (hT : 0 < T) {fin : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fin)] {f : ℝ → Phase → ℝ}
    {Φ : (N : ℕ) → ℝ → Config N → Config N}
    (hΦ : ∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) {m : ℕ}
    {t : Fin m → ℝ} {φ : Fin m → Phase → ℝ} (hφ : ∀ k, Continuous (φ k))
    {b : Fin m → ℝ → Phase → ℝ} (hbΛ : ∀ k, ∃ Λ : ℝ, AdjointC2b T Λ (b k)) (N : ℕ) :
    AEMeasurable (sampleFluctVector f Φ t φ b N) (sampleLaw fin) := by
  sorry

/-- A.S5.11 piece: for `N ≥ 2`, integrals of `g(sampleFluctVector)` against `sampleLaw` are the
integrals of `g(fluctVector)` against `initialLaw fin N` (`map_firstN_sampleLaw`,
`integral_map`). -/
theorem integral_sampleFluctVector {ω : ℝ} {fin : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fin)] {f : ℝ → Phase → ℝ}
    {Φ : (N : ℕ) → ℝ → Config N → Config N}
    (hΦ : ∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) {m : ℕ}
    {t : Fin m → ℝ} {φ : Fin m → Phase → ℝ} (hφ : ∀ k, Continuous (φ k))
    (b : Fin m → ℝ → Phase → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ) :
    ∫ x, g (sampleFluctVector f Φ t φ b N x) ∂(sampleLaw fin) =
      ∫ Z₀, g (fluctVector f (Φ N) t φ Z₀) ∂(initialLaw fin N) := by
  sorry

/-- Remark 7 holds (A.S5.11): the finite-dimensional statement (the `H^{-r}` path-space part is
Stage B, D13). -/
theorem fluctuation_clt_holds : FluctuationStatement := by
  intro ω hω T hT c hc M B fin hfin f hf h0 Φ hΦ m t ht φ hφ b hb hbΛ g
  have := initialMeasure_isProbability hfin
  have hφc : ∀ k, Continuous (φ k) := fun k => (hφ k).1.continuous
  have hD : TendstoInDistribution (sampleFluctVector f Φ t φ b) atTop id
      (fun _ => sampleLaw fin) (multivariateGaussian 0 (fluctCovMatrix f b)) :=
    tendstoInDistribution_of_tendstoInMeasure_sub _ _ (clt_initialFluctVector h0 hT hbΛ)
      (sampleFluctVector_sub_tendstoInMeasure hω hT hc hfin hf h0 hΦ ht hb hbΛ)
      (aemeasurable_sampleFluctVector hT hΦ hφc hbΛ)
  have h2 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hD.forall_aemeasurable
    hD.aemeasurable_limit).1 hD g
  have h3 : Tendsto (fun N : ℕ => ∫ x, g (sampleFluctVector f Φ t φ b N x) ∂(sampleLaw fin))
      atTop (𝓝 (∫ y, g y ∂(multivariateGaussian 0 (fluctCovMatrix f b)))) := h2
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact integral_sampleFluctVector hΦ hφc b hN g

end CoulombCutoff
