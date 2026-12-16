module

public import CoulombCutoff.Short.S5Consequences.FluctIdentity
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

/-- Remark 7 holds (A.S5.11): the finite-dimensional statement (the `H^{-r}` path-space part is
Stage B, D13). -/
theorem fluctuation_clt_holds : FluctuationStatement := by
  sorry

end CoulombCutoff
