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

/-- `firstN N` is measurable (A.S5.11 helper). -/
lemma measurable_firstN (N : ℕ) : Measurable (firstN N) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The fluctuation vector is continuous in the initial configuration when the flow maps and the
test functions are continuous (A.S5.11 helper). -/
lemma continuous_fluctVector (f : ℝ → Phase → ℝ) {N m : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : ∀ s, Continuous (Φ s)) (t : Fin m → ℝ) {φ : Fin m → Phase → ℝ}
    (hφ : ∀ k, Continuous (φ k)) : Continuous (fluctVector f Φ t φ) := by
  unfold fluctVector fluctPairing fluctSum
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_const.mul
    (continuous_finsetSum _ fun i _ =>
      ((hφ k).comp ((continuous_apply i).comp (hΦ (t k)))).sub continuous_const))

/-- `initialFluctVector` is the fluctuation vector of the identity flow at time `0` with test
functions `b_k(0)` (A.S5.11 helper). -/
lemma initialFluctVector_eq (f : ℝ → Phase → ℝ) {m : ℕ} (b : Fin m → ℝ → Phase → ℝ) (N : ℕ)
    (x : ℕ → Phase) :
    initialFluctVector f b N x =
      fluctVector f (fun _ Z => Z) (fun _ => 0) (fun k => b k 0) (firstN N x) := rfl

/-- An adjoint solution in `C²_b` is continuous at time `0` (A.S5.11 helper). -/
lemma continuous_adjoint_zero {T : ℝ} (hT : 0 < T) {b : ℝ → Phase → ℝ}
    (hb : ∃ Λ : ℝ, AdjointC2b T Λ b) : Continuous (b 0) := by
  obtain ⟨Λ, h⟩ := hb
  exact (h.contDiff 0 ⟨by linarith, by linarith⟩).continuous

/-- An adjoint solution in `C²_b` is bounded at time `0` (A.S5.11 helper). -/
lemma abs_adjoint_zero_le {T : ℝ} (hT : 0 < T) {Λ : ℝ} {b : ℝ → Phase → ℝ}
    (hb : AdjointC2b T Λ b) (z : Phase) : |b 0 z| ≤ Λ := by
  have h := hb.bound 0 ⟨by linarith, by linarith⟩ 0 (by norm_num) z
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h

/-- The Euclidean norm is at most the `ℓ¹` norm (A.S5.11 helper). -/
lemma norm_le_sum_abs_euclidean {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ‖v‖ ≤ ∑ k, |v k| := by
  have h0 : 0 ≤ ∑ k, |v k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left h0]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |v k|)
      fun k _ => abs_nonneg _

/-- A.S5.11 piece: the first `N` coordinates of an `f_in^{⊗ℕ}` sample have law
`initialLaw fin N` (`Measure.pi_eq` on boxes and `Measure.infinitePi_pi`, or
`Measure.infinitePi_map_restrict` transported along `Fin N ≃ range N`). -/
theorem map_firstN_sampleLaw {fin : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fin)]
    (N : ℕ) : (sampleLaw fin).map (firstN N) = initialLaw fin N := by
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => initialMeasure fin)
    (f := (Fin.val : Fin N → ℕ)) Fin.val_injective
  rw [Measure.infinitePi_eq_pi (μ := fun _ : Fin N => initialMeasure fin)] at h
  exact h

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
  set μ0 := initialMeasure fin with hμ0
  have hv : vlasovMeasure f 0 = μ0 := by rw [hμ0]; unfold vlasovMeasure initialMeasure; rw [h0]
  have hb0 : ∀ k, Continuous (b k 0) := fun k => continuous_adjoint_zero hT (hb k)
  -- the one-sample vector `F z = (b_k(0)(z))_k` and the i.i.d. sequence `X n x = F (x n)`
  set F : Phase → EuclideanSpace ℝ (Fin m) := fun z => WithLp.toLp 2 (fun k => b k 0 z) with hF
  have hFm : Measurable F := ((PiLp.continuous_toLp 2 _).comp (continuous_pi hb0)).measurable
  set X : ℕ → (ℕ → Phase) → EuclideanSpace ℝ (Fin m) := fun n x => F (x n) with hX
  have hmap : ∀ n, (sampleLaw fin).map (fun x : ℕ → Phase => x n) = μ0 := fun n =>
    Measure.infinitePi_map_eval _ n
  have hindep : iIndepFun X (sampleLaw fin) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ0) (X := fun _ => F) (fun _ => hFm)
  have hident : ∀ n, IdentDistrib (X n) (X 0) (sampleLaw fin) (sampleLaw fin) := fun n =>
    { aemeasurable_fst := (hFm.comp (measurable_pi_apply n)).aemeasurable
      aemeasurable_snd := (hFm.comp (measurable_pi_apply 0)).aemeasurable
      map_eq := by
        rw [show X n = F ∘ (fun x => x n) from rfl, show X 0 = F ∘ (fun x => x 0) from rfl,
          ← Measure.map_map hFm (measurable_pi_apply n),
          ← Measure.map_map hFm (measurable_pi_apply 0), hmap, hmap] }
  have hXmem : MemLp (X 0) 2 (sampleLaw fin) := by
    refine MemLp.of_eval_piLp fun k => ?_
    obtain ⟨Λ, hΛ⟩ := hb k
    exact MemLp.of_bound ((hb0 k).measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable Λ
      (ae_of_all _ fun x => by simpa [X, F] using abs_adjoint_zero_le hT hΛ (x 0))
  have hcov : ∀ i j, cov[(X 0 · i), (X 0 · j); sampleLaw fin] = fluctCovMatrix f b i j := by
    intro i j
    simp only [fluctCovMatrix, hv]
    rw [← hmap 0, covariance_map (hb0 i).aestronglyMeasurable (hb0 j).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable]
    rfl
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub
    (P' := multivariateGaussian 0 (fluctCovMatrix f b)) (Y := id) HasLaw.id hcov hXmem hindep
    hident
  have hmean : ∀ k, (∫ x, X 0 x ∂(sampleLaw fin)) k = ∫ z, b k 0 z ∂(vlasovMeasure f 0) := by
    intro k
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
      (hXmem.integrable (by norm_num))
    simp only [EuclideanSpace.coe_proj] at h1
    rw [← h1, hv, ← hmap 0, integral_map (measurable_pi_apply 0).aemeasurable
      (hb0 k).aestronglyMeasurable]
  have heq : initialFluctVector f b = fun (n : ℕ) x ↦ (√n)⁻¹ •
      (∑ k ∈ Finset.range n, X k x - (n : ℝ) • ∫ y, X 0 y ∂(sampleLaw fin)) := by
    funext n x
    ext k
    have hs : (√(n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n)]
    simp only [initialFluctVector, fluctPairing, fluctSum, PiLp.smul_apply, PiLp.sub_apply,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.toLp_apply, smul_eq_mul, hmean, hs]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j => b k 0 (x j)) n
  rw [heq]
  exact hclt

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
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  choose Λ hΛ using hbΛ
  set δ : ℝ := ε / (m + 1) with hδdef
  have hδ : 0 < δ := by positivity
  -- the bad events of `fluct_increment_tendsto`, one per coordinate
  set A : Fin m → (N : ℕ) → Set (Config N) := fun k N => {Z₀ | δ < (N : ℝ) ^ (-(1 / 2 : ℝ)) *
    |fluctSum f (b k) (t k) (Φ N (t k) Z₀) - fluctSum f (b k) 0 Z₀|} with hA
  have hAt : ∀ k, Tendsto (fun N : ℕ => initialLaw fin N (A k N)) atTop (𝓝 0) := fun k =>
    fluct_increment_tendsto ω hω T hT c hc M B (Λ k) fin hfin f hf h0 (b k)
      (hb k).toIsAdjointEquation (hΛ k) Φ hΦ (t k) (ht k) δ hδ
  have hsum : Tendsto (fun N : ℕ => ∑ k, initialLaw fin N (A k N)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun k _ => hAt k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hsub : {x | ε ≤ ‖(sampleFluctVector f Φ t φ b - initialFluctVector f b) N x -
      (0 : (ℕ → Phase) → EuclideanSpace ℝ (Fin m)) x‖} ⊆ ⋃ k, firstN N ⁻¹' A k N := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hx
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hcon
    set v := sampleFluctVector f Φ t φ b N x - initialFluctVector f b N x with hvdef
    -- coordinate `k` is `N^{-1/2}` times the increment of `fluctSum b_k`, by `b_k(t_k) = φ_k`
    have hcoord : ∀ k, v k = (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        (fluctSum f (b k) (t k) (Φ N (t k) (firstN N x)) - fluctSum f (b k) 0 (firstN N x)) := by
      intro k
      have hterm := (hb k).terminal
      simp only [hvdef, sampleFluctVector, hN, ite_true, initialFluctVector, fluctVector,
        fluctPairing, PiLp.sub_apply]
      rw [mul_sub]
      congr 2
      simp only [fluctSum, hterm]
    have hk : ∀ k, |v k| ≤ δ := by
      intro k
      have h := hcon k
      simp only [hA, Set.mem_ofPred_eq, not_lt] at h
      rw [hcoord k, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)))]
      exact h
    have h1 : ‖v‖ ≤ m * δ := (norm_le_sum_abs_euclidean v).trans
      (by simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k)
    have h2 : (m : ℝ) * δ < ε := by
      rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  calc _ ≤ sampleLaw fin (⋃ k, firstN N ⁻¹' A k N) := measure_mono hsub
    _ ≤ ∑ k, sampleLaw fin (firstN N ⁻¹' A k N) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k, initialLaw fin N (A k N) := Finset.sum_le_sum fun k _ =>
        (Measure.le_map_apply (measurable_firstN N).aemeasurable _).trans_eq
          (by rw [map_firstN_sampleLaw])

/-- A.S5.11 piece: the sample fluctuation vectors are measurable (`continuous_particleFlow`,
continuity of `φ_k` and `b_k(0)`, measurability of `firstN`). -/
theorem aemeasurable_sampleFluctVector {ω : ℝ} {T : ℝ} (hT : 0 < T) {fin : Phase → ℝ}
    [IsProbabilityMeasure (initialMeasure fin)] {f : ℝ → Phase → ℝ}
    {Φ : (N : ℕ) → ℝ → Config N → Config N}
    (hΦ : ∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) {m : ℕ}
    {t : Fin m → ℝ} {φ : Fin m → Phase → ℝ} (hφ : ∀ k, Continuous (φ k))
    {b : Fin m → ℝ → Phase → ℝ} (hbΛ : ∀ k, ∃ Λ : ℝ, AdjointC2b T Λ (b k)) (N : ℕ) :
    AEMeasurable (sampleFluctVector f Φ t φ b N) (sampleLaw fin) := by
  refine Measurable.aemeasurable ?_
  by_cases hN : 2 ≤ N
  · have hc := continuous_particleFlow (hΦ N hN) (by omega)
    have heq : sampleFluctVector f Φ t φ b N = fun x => fluctVector f (Φ N) t φ (firstN N x) :=
      funext fun x => by simp [sampleFluctVector, hN]
    rw [heq]
    exact (continuous_fluctVector f (fun s => hc.comp (Continuous.prodMk_right s)) t
      hφ).measurable.comp (measurable_firstN N)
  · have heq : sampleFluctVector f Φ t φ b N = fun x =>
        fluctVector f (fun _ Z => Z) (fun _ => 0) (fun k => b k 0) (firstN N x) :=
      funext fun x => by simp [sampleFluctVector, hN, initialFluctVector_eq]
    rw [heq]
    exact (continuous_fluctVector f (Φ := fun _ (Z : Config N) => Z) (fun _ => continuous_id) _
      fun k => continuous_adjoint_zero hT (hbΛ k)).measurable.comp (measurable_firstN N)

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
  have hc := continuous_particleFlow (hΦ N hN) (by omega)
  have hv : Continuous (fluctVector f (Φ N) t φ) :=
    continuous_fluctVector f (fun s => hc.comp (Continuous.prodMk_right s)) t hφ
  have heq : ∀ x, sampleFluctVector f Φ t φ b N x = fluctVector f (Φ N) t φ (firstN N x) :=
    fun x => by simp [sampleFluctVector, hN]
  simp_rw [heq]
  rw [← map_firstN_sampleLaw N]
  exact (integral_map (measurable_firstN N).aemeasurable
    (g.continuous.comp hv).aestronglyMeasurable).symm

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
