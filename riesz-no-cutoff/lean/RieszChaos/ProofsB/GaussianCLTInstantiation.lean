module

public import RieszChaos.ProofsB.GaussianCLTTransfer
public import RieszChaos.ProofsB.QuadRepErrorArithmetic
public import RieszChaos.ProofsB.BackwardAdjointProof
public import RieszChaos.ProofsB.M3BackwardIdentity

/-!
# Corrected Gaussian quadratic CLT

The `X` CLT is unconditional in the empirical law.  The `Y` CLT uses the
sixth-moment bound for `U_τ^* φ` supplied by `GaussianBackwardTestAdjoint`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Set Complex
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- `n`-indexed (`n + 1` particles) CLT for the `X` vector under the Gaussian
reference law. -/
theorem gaussianQuadraticCLTX_core
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (l : ℕ → ℕ) (φ : ∀ n : ℕ, Fin (l n) → Phase → ℝ)
    (hφ : ∀ n : ℕ, ∀ a : Fin (l n), IsCentredTest (vlasovMeasure f 0) (φ n a))
    (horth : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l n) => centredTestClass (vlasovMeasure f 0) (φ n a) (hφ n a)))
    (τ : ℕ → ℝ) (hτ : ∀ᶠ n : ℕ in atTop, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (hm : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ))
    (hCb : ∀ n : ℕ, ∀ a : Fin (l n), IsCbBound 3 (φ n a) (C3 * (m n : ℝ) ^ 6))
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ C6 * (m n : ℝ) ^ 6)
    (Slim : ℝ) (hSlim : 0 < Slim)
    (hS : Tendsto (fun n : ℕ =>
      gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)))
      atTop (𝓝 Slim))
    (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (referenceLaw f (fun _ => 0) (n + 1) .gaussian (τ n)).real
        {Z : Config (n + 1) |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))
            (gaussPLVectorX D.Φ (τ n) (φ n) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  let B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ :=
    fun n => gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)
  let hB : ∀ n : ℕ, (B n).IsHermitian :=
    fun n => gaussPLTubeCovMatrix_isHermitian D (τ n) (φ n) (hφ n)
  let S : ℕ → ℝ := fun n => gaussPLMatrixEnergy (B n)
  let d : ℕ → ℝ := fun n => Real.sqrt (2 * S n)
  let CB : ℕ → ℝ := fun n => ‖B n‖
  let μX : ∀ n : ℕ, Measure (Euc (l n)) := fun n => gaussPLXLaw f (φ n)
  let μG : ∀ n : ℕ, Measure (Euc (l n)) := fun n => stdGaussian (Euc (l n))
  let AX : ℝ := gaussPLXPolyConst C3 C6
  let AG : ℝ := gaussPLStdPolyConst C6
  let Aconst : ℝ := AX + AG
  have hAX0 : 0 ≤ AX := gaussPLXPolyConst_nonneg C3 C6 hC3 hC6
  have hAG0 : 0 ≤ AG := gaussPLStdPolyConst_nonneg C6 hC6
  have hAconst0 : 0 ≤ Aconst := add_nonneg hAX0 hAG0
  let M2 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 18
  let M4 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 36
  let M6 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 54
  have hm0all : ∀ n : ℕ, (0 : ℝ) ≤ (m n : ℝ) := fun n => Nat.cast_nonneg _
  haveI hprobX : ∀ n : ℕ, IsProbabilityMeasure (μX n) := by
    intro n
    dsimp [μX, gaussPLXLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_testVec (φ n) (hφ n)).aemeasurable).2 inferInstance
  haveI hprobG : ∀ n : ℕ, IsProbabilityMeasure (μG n) := by
    intro n
    dsimp [μG]
    infer_instance
  have hStend : Tendsto S atTop (𝓝 Slim) := by simpa [S, B] using hS
  have hSpos : ∀ᶠ n : ℕ in atTop, 0 < S n := (tendsto_order.mp hStend).1 0 hSlim
  have hd_event : ∀ᶠ n : ℕ in atTop, 0 < d n := by
    filter_upwards [hSpos] with n hn
    dsimp [d]
    rw [Real.sqrt_pos]
    positivity
  have hCB_tend : Tendsto CB atTop (𝓝 0) := by
    simpa [CB, B] using tendsto_tubeCovMatrix_norm_zero D hT hτ hτ0 φ hφ horth
  have hCB_bound : ∀ᶠ n : ℕ in atTop, 0 ≤ CB n ∧ CB n ≤ 1 := by
    filter_upwards [(tendsto_order.mp hCB_tend).2 1 zero_lt_one] with n hn
    exact ⟨by dsimp [CB]; exact norm_nonneg _, le_of_lt hn⟩
  have hCBnn : ∀ n : ℕ, 0 ≤ CB n := fun n => by dsimp [CB]; exact norm_nonneg _
  have hCBop : ∀ n : ℕ, ∀ x : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) x‖ ≤ CB n * ‖x‖ :=
    fun n x => toEuclideanCLM_norm_le_of_matrix_norm (B n) x
  have hev_eig : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε := by
    intro ε hε
    simpa [B, hB] using
      eventually_abs_eigenvalue_tubeCovMatrix_le D hT hτ hτ0 φ hφ horth hε
  have hsum_std : Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / (d n) ^ 2)
      atTop (𝓝 (1 / 2)) := by
    refine stdGaussian_hsum_tendsto l B hB Slim hSlim hStend d ?_
    filter_upwards with n
    rfl
  have hdlim : Tendsto d atTop (𝓝 (Real.sqrt (2 * Slim))) := by
    have h2 : Tendsto (fun n : ℕ => 2 * S n) atTop (𝓝 (2 * Slim)) :=
      hStend.const_mul 2
    exact (Real.continuous_sqrt.tendsto (2 * Slim)).comp (by simpa [d] using h2)
  have hmax_std : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε * d n :=
    stdGaussian_hmax_of_eventually l B hB Slim hSlim d hdlim hev_eig
  have hGauss : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (B n).trace (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    intro t
    exact hGauss_std l B hB d hd_event hsum_std hmax_std t
  -- integrability all `n`
  have hAtest0 : ∀ n : ℕ, 0 ≤ C3 * (m n : ℝ) ^ 6 := by
    intro n
    exact mul_nonneg hC3 (pow_nonneg (hm0all n) 6)
  have h2Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n) (hAtest0 n) (hCb n) 1).1
    simpa [μX] using h
  have h4Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n) (hAtest0 n) (hCb n) 2).1
    simpa [μX] using h
  have h6Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n) (hAtest0 n) (hCb n) 3).1
    simpa [μX] using h
  have h2G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μG n) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 1 (by norm_num)).1
    simpa [μG] using h
  have h4G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μG n) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 2 (by norm_num)).1
    simpa [μG] using h
  have h6G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μG n) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 3 (by norm_num)).1
    simpa [μG] using h
  have hmeanZ : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μX n) = 0 :=
    fun n a => gaussPLXLaw_integral_coord_zero (f := f) (φ n) (hφ n) a
  have hmeanG : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μG n) = 0 :=
    fun n a => stdGaussian_integral_coord_zero (l n) a
  have hsecond : ∀ n : ℕ, ∀ a b : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μX n) =
        ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μG n) :=
    fun n a b => gaussPLXLaw_cov_eq_stdGaussian (f := f) (φ n) (hφ n) (horth n) a b
  have hmom : ∀ᶠ n : ℕ in atTop,
      0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μX n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μX n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μX n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n := by
    filter_upwards [hm, hl] with n hmn hln
    rcases hmn with ⟨hm1, _⟩
    have hm0 : (0 : ℝ) ≤ (m n : ℝ) := hm0all n
    have hX := gaussPLXLaw_poly_moments (f := f) (φ n) (hφ n) (horth n)
      hC3 hC6 hm1 (hCb n) hln
    have hG := stdGaussian_poly_moments (l := l n) hC6 hm1 hln
    rcases hX with ⟨_, _, _, hX2, hX4, hX6⟩
    rcases hG with ⟨_, _, _, hG2, hG4, hG6⟩
    have hM2nn : 0 ≤ M2 n := mul_nonneg hAconst0 (pow_nonneg hm0 18)
    have hM4nn : 0 ≤ M4 n := mul_nonneg hAconst0 (pow_nonneg hm0 36)
    have hM6nn : 0 ≤ M6 n := mul_nonneg hAconst0 (pow_nonneg hm0 54)
    have hleX2 : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μX n)) ≤ M2 n := by
      have hAXle : AX ≤ Aconst := by dsimp [Aconst]; linarith
      exact hX2.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 18))
    have hleX4 : (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μX n)) ≤ M4 n := by
      have hAXle : AX ≤ Aconst := by dsimp [Aconst]; linarith
      exact hX4.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 36))
    have hleX6 : (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μX n)) ≤ M6 n := by
      have hAXle : AX ≤ Aconst := by dsimp [Aconst]; linarith
      exact hX6.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 54))
    have hleG2 : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n := by
      have hAGle : AG ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG2.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 18))
    have hleG4 : (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n := by
      have hAGle : AG ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG4.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 36))
    have hleG6 : (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n := by
      have hAGle : AG ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG6.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 54))
    exact ⟨hM2nn, hM4nn, hM6nn, hleX2, hleX4, hleX6, hleG2, hleG4, hleG6⟩
  have hd_lower : ∃ d0 : ℝ, 0 < d0 ∧ ∀ᶠ n : ℕ in atTop, d0 ≤ d n := by
    let L : ℝ := Real.sqrt (2 * Slim)
    have hLpos : 0 < L := Real.sqrt_pos.mpr (by positivity)
    refine ⟨L / 2, by positivity, ?_⟩
    have hlt : ∀ᶠ n : ℕ in atTop, L / 2 < d n :=
      (tendsto_order.mp hdlim).1 (L / 2) (by linarith)
    filter_upwards [hlt] with n hn
    exact le_of_lt hn
  have hMnn : ∀ᶠ n : ℕ in atTop, 0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n :=
    Filter.Eventually.of_forall fun n =>
      ⟨mul_nonneg hAconst0 (pow_nonneg (hm0all n) 18),
       mul_nonneg hAconst0 (pow_nonneg (hm0all n) 36),
       mul_nonneg hAconst0 (pow_nonneg (hm0all n) 54)⟩
  have hMpoly : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      M2 n ≤ A * (m n : ℝ) ^ 18 ∧
      M4 n ≤ A * (m n : ℝ) ^ 36 ∧
      M6 n ≤ A * (m n : ℝ) ^ 54 := by
    refine ⟨Aconst, hAconst0, Filter.Eventually.of_forall fun n => ?_⟩
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  have hrep : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0) := by
    intro t
    exact quadRepError_tendsto_zero m d CB M2 M4 M6 t hd_lower ⟨1, zero_le_one, hCB_bound⟩ hMnn hm hMpoly
  have hprod := product_quadratic_CDF_tendsto_eventual l B hB (fun n => (B n).trace) d
    hd_event CB hCBnn hCBop μX μG h2Z h4Z h6Z h2G h4G h6G hmeanZ hmeanG hsecond
    M2 M4 M6 hmom hrep hGauss x
  rw [standardNormalCDF, ProbabilityTheory.cdf_eq_real]
  refine hprod.congr' ?_
  filter_upwards [hτ] with n hn
  have hmem : τ n ∈ profileTimeInterval T := ⟨le_of_lt hn.1, by linarith [hn.2]⟩
  have heq := measureReal_X_quadCDF_eq D (τ := τ n) hmem n (φ n) (hφ n) (B n) (d n) x
  simpa [B, S, d, μX] using heq.symm

end

end RieszChaos.PathLossMixture

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- `n`-indexed CLT for the `Y` vector under the initial product law, with
the backward sixth moment supplied by `GaussianBackwardTestAdjoint`. -/
theorem gaussianQuadraticCLTY_core
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    (l : ℕ → ℕ) (φ : ∀ n : ℕ, Fin (l n) → Phase → ℝ)
    (hφ : ∀ n : ℕ, ∀ a : Fin (l n), IsCentredTest (vlasovMeasure f 0) (φ n a))
    (horth : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l n) => centredTestClass (vlasovMeasure f 0) (φ n a) (hφ n a)))
    (τ : ℕ → ℝ) (hτ : ∀ n : ℕ, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (hm : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ))
    (hCb : ∀ n : ℕ, ∀ a : Fin (l n), IsCbBound 3 (φ n a) (C3 * (m n : ℝ) ^ 6))
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ C6 * (m n : ℝ) ^ 6)
    (Slim : ℝ) (hSlim : 0 < Slim)
    (hS : Tendsto (fun n : ℕ =>
      gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)))
      atTop (𝓝 Slim))
    (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (initialProductLaw (f 0) (n + 1)).real
        {Z0 : Config (n + 1) |
          (gaussPLQuadraticForm (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))
              (gaussPLVectorY D (τ n) (φ n) (hφ n) Z0) -
            gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  let B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ :=
    fun n => gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)
  let hB : ∀ n : ℕ, (B n).IsHermitian :=
    fun n => gaussPLTubeCovMatrix_isHermitian D (τ n) (φ n) (hφ n)
  let S : ℕ → ℝ := fun n => gaussPLMatrixEnergy (B n)
  let d : ℕ → ℝ := fun n => Real.sqrt (2 * S n)
  let CB : ℕ → ℝ := fun n => ‖B n‖
  let μY : ∀ n : ℕ, Measure (Euc (l n)) :=
    fun n => gaussPLYLaw D (τ := τ n) (φ n) (hφ n)
  let μG : ∀ n : ℕ, Measure (Euc (l n)) :=
    fun n => ProofsB.eigenGaussianLaw (B n) (hB n)
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hT
  let MB0 : ℝ := MU ^ 2 + 1
  have hMB0 : 1 ≤ MB0 := by dsimp [MB0]; nlinarith
  have hMB00 : 0 ≤ MB0 := le_trans zero_le_one hMB0
  let AY : ℝ := gaussPLYPolyConst (Classical.choose hback) C3 C6
  let AGE : ℝ := gaussPLEigenPolyConst MB0 C6
  have hAY0 : 0 ≤ AY := by
    dsimp [AY, gaussPLYPolyConst]
    positivity
  have hAGE0 : 0 ≤ AGE := gaussPLEigenPolyConst_nonneg MB0 C6 hMB0 hC6
  let Aconst : ℝ := AY + AGE
  have hAconst0 : 0 ≤ Aconst := add_nonneg hAY0 hAGE0
  let M2 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 18
  let M4 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 36
  let M6 : ℕ → ℝ := fun n => Aconst * (m n : ℝ) ^ 54
  have hm0all : ∀ n : ℕ, (0 : ℝ) ≤ (m n : ℝ) := fun n => Nat.cast_nonneg _
  have hτmem : ∀ n : ℕ, τ n ∈ profileTimeInterval T :=
    fun n => ⟨le_of_lt (hτ n).1, by linarith [(hτ n).2]⟩
  have hprobY : ∀ n : ℕ, IsProbabilityMeasure (μY n) := by
    intro n
    dsimp [μY, gaussPLYLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_yVec D (τ := τ n) (φ n) (hφ n)).aemeasurable).2 inferInstance
  haveI : ∀ n : ℕ, IsProbabilityMeasure (μY n) := hprobY
  haveI : ∀ n : ℕ, IsProbabilityMeasure (μG n) := by
    intro n
    dsimp [μG]
    infer_instance
  have hStend : Tendsto S atTop (𝓝 Slim) := by simpa [S, B] using hS
  have hSpos : ∀ᶠ n : ℕ in atTop, 0 < S n := (tendsto_order.mp hStend).1 0 hSlim
  have hd_event : ∀ᶠ n : ℕ in atTop, 0 < d n := by
    filter_upwards [hSpos] with n hn
    dsimp [d]
    rw [Real.sqrt_pos]
    positivity
  have hCB_tend : Tendsto CB atTop (𝓝 0) := by
    simpa [CB, B] using tendsto_tubeCovMatrix_norm_zero D hT
      (Filter.Eventually.of_forall hτ) hτ0 φ hφ horth
  have hCB_bound : ∀ᶠ n : ℕ in atTop, 0 ≤ CB n ∧ CB n ≤ 1 := by
    filter_upwards [(tendsto_order.mp hCB_tend).2 1 zero_lt_one] with n hn
    exact ⟨by dsimp [CB]; exact norm_nonneg _, le_of_lt hn⟩
  have hCBnn : ∀ n : ℕ, 0 ≤ CB n := fun n => by dsimp [CB]; exact norm_nonneg _
  have hCBop : ∀ n : ℕ, ∀ x : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) x‖ ≤ CB n * ‖x‖ :=
    fun n x => toEuclideanCLM_norm_le_of_matrix_norm (B n) x
  have hev_eig : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε := by
    intro ε hε
    simpa [B, hB] using
      eventually_abs_eigenvalue_tubeCovMatrix_le D hT
        (Filter.Eventually.of_forall hτ) hτ0 φ hφ horth hε
  have hsum_eigen : Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n),
        ((hB n).eigenvalues i * (1 + (hB n).eigenvalues i)) ^ 2) / (d n) ^ 2)
      atTop (𝓝 (1 / 2)) := by
    refine eigenGaussian_hsum_tendsto l B hB Slim hSlim hStend d ?_ hev_eig
    filter_upwards with n
    rfl
  have hdlim : Tendsto d atTop (𝓝 (Real.sqrt (2 * Slim))) := by
    have h2 : Tendsto (fun n : ℕ => 2 * S n) atTop (𝓝 (2 * Slim)) :=
      hStend.const_mul 2
    exact (Real.continuous_sqrt.tendsto (2 * Slim)).comp (by simpa [d] using h2)
  have hmax_eigen : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i : Fin (l n),
      |(hB n).eigenvalues i * (1 + (hB n).eigenvalues i)| ≤ ε * d n :=
    eigenGaussian_hmax_of_eventually l B hB Slim hSlim d hdlim hev_eig
  have hpos : ∀ n : ℕ, ∀ i : Fin (l n), 0 ≤ 1 + (hB n).eigenvalues i :=
    fun n i => one_add_gaussPLTubeCovMatrix_eigenvalues_nonneg D (τ n) (φ n) (hφ n)
      (horth n) i
  have hGauss : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) ((B n).trace + S n) (d n)
            (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    intro t
    have h := hGauss_eigen l B hB hpos d hd_event hsum_eigen hmax_eigen t
    refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
    have hc : (B n).trace + S n =
        (B n).trace + ∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2 := by
      rw [show S n = gaussPLMatrixEnergy (B n) from rfl,
        gaussPLMatrixEnergy_eq_sum_eigen_sq (B n) (hB n)]
    simp only [μG, hc]
  -- integrability all `n`
  have hAtest0 : ∀ n : ℕ, 0 ≤ C3 * (m n : ℝ) ^ 6 := by
    intro n
    exact mul_nonneg hC3 (pow_nonneg (hm0all n) 6)
  have h6Yint : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μY n) := by
    intro n
    obtain ⟨hyint, hybound⟩ :=
      yVec_norm_six_bound_of_backwardAdjoint D hback (φ n) (hφ n)
        (hAtest0 n) (hCb n) (hτmem n)
    have h := (gaussPLYLaw_norm_six_le D (τ := τ n) (φ n) (hφ n) hyint
      (M6 := (l n : ℝ) ^ 3 * ((2 * Classical.choose hback) *
        (C3 * (m n : ℝ) ^ 6)) ^ 6) hybound).1
    simpa [μY] using h
  have h2Y : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μY n) :=
    fun n => integrable_norm_pow_le 2 6 (by norm_num) (h6Yint n)
  have h4Y : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μY n) :=
    fun n => integrable_norm_pow_le 4 6 (by norm_num) (h6Yint n)
  have h2G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μG n) := by
    intro n
    let MBall : ℝ := 1 + ∑ i : Fin (l n), |(hB n).eigenvalues i|
    have hMBall1 : 1 ≤ MBall := by
      dsimp [MBall]
      have : 0 ≤ ∑ i : Fin (l n), |(hB n).eigenvalues i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hMBall : ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ MBall := by
      intro i
      dsimp [MBall]
      have hle : |(hB n).eigenvalues i| ≤
          ∑ j : Fin (l n), |(hB n).eigenvalues j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg ((hB n).eigenvalues j))
          (Finset.mem_univ i)
      linarith
    have h := (eigenGaussianLaw_norm_pow2_moments (B n) (hB n) (hpos n)
      MBall hMBall1 hMBall 1 (by norm_num)).1
    simpa [μG] using h
  have h4G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μG n) := by
    intro n
    let MBall : ℝ := 1 + ∑ i : Fin (l n), |(hB n).eigenvalues i|
    have hMBall1 : 1 ≤ MBall := by
      dsimp [MBall]
      have : 0 ≤ ∑ i : Fin (l n), |(hB n).eigenvalues i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hMBall : ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ MBall := by
      intro i
      dsimp [MBall]
      have hle : |(hB n).eigenvalues i| ≤
          ∑ j : Fin (l n), |(hB n).eigenvalues j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg ((hB n).eigenvalues j))
          (Finset.mem_univ i)
      linarith
    have h := (eigenGaussianLaw_norm_pow2_moments (B n) (hB n) (hpos n)
      MBall hMBall1 hMBall 2 (by norm_num)).1
    simpa [μG] using h
  have h6G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μG n) := by
    intro n
    let MBall : ℝ := 1 + ∑ i : Fin (l n), |(hB n).eigenvalues i|
    have hMBall1 : 1 ≤ MBall := by
      dsimp [MBall]
      have : 0 ≤ ∑ i : Fin (l n), |(hB n).eigenvalues i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hMBall : ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ MBall := by
      intro i
      dsimp [MBall]
      have hle : |(hB n).eigenvalues i| ≤
          ∑ j : Fin (l n), |(hB n).eigenvalues j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg ((hB n).eigenvalues j))
          (Finset.mem_univ i)
      linarith
    have h := (eigenGaussianLaw_norm_pow2_moments (B n) (hB n) (hpos n)
      MBall hMBall1 hMBall 3 (by norm_num)).1
    simpa [μG] using h
  have hmeanY : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μY n) = 0 :=
    fun n a => gaussPLYLaw_integral_coord_zero D hT (hτmem n) (φ n) (hφ n) a
  have hmeanG : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μG n) = 0 :=
    fun n a => eigenGaussianLaw_integral_coord_zero (B n) (hB n) a
  have hMB_n : ∀ n : ℕ, ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ MB0 := by
    intro n i
    have h := (tubeCovMatrix_norm_bound D (τ := τ n) (φ n) (hφ n) (horth n)
      hMU0 (hMU (τ n) (hτmem n))).2 i
    simpa [B, hB, MB0] using h
  have hsecond : ∀ n : ℕ, ∀ a b : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μY n) =
        ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μG n) := by
    intro n a b
    exact gaussPLYLaw_cov_eq_eigenGaussianLaw D hT (hτmem n) (φ n) (hφ n)
      (horth n) hMB0 (hMB_n n) a b
  have hmom : ∀ᶠ n : ℕ in atTop,
      0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μY n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μY n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μY n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n := by
    filter_upwards [hm, hl] with n hmn hln
    rcases hmn with ⟨hm1, _⟩
    have hm0 : (0 : ℝ) ≤ (m n : ℝ) := hm0all n
    have hY := gaussPLYLaw_poly_moments_of_backwardAdjoint D hback (φ n) (hφ n)
      hC3 hC6 hm1 (hCb n) hln (hτmem n)
    have hG := eigenGaussianLaw_poly_moments (B n) (hB n) (hpos n)
      hMB0 (hMB_n n) hC6 hm1 hln
    rcases hY with ⟨_, _, _, hY2, hY4, hY6⟩
    rcases hG with ⟨_, _, _, hG2, hG4, hG6⟩
    have hM2nn : 0 ≤ M2 n := mul_nonneg hAconst0 (pow_nonneg hm0 18)
    have hM4nn : 0 ≤ M4 n := mul_nonneg hAconst0 (pow_nonneg hm0 36)
    have hM6nn : 0 ≤ M6 n := mul_nonneg hAconst0 (pow_nonneg hm0 54)
    have hleY2 : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μY n)) ≤ M2 n := by
      have hAYle : AY ≤ Aconst := by dsimp [Aconst]; linarith
      exact hY2.trans (mul_le_mul_of_nonneg_right hAYle (pow_nonneg hm0 18))
    have hleY4 : (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μY n)) ≤ M4 n := by
      have hAYle : AY ≤ Aconst := by dsimp [Aconst]; linarith
      exact hY4.trans (mul_le_mul_of_nonneg_right hAYle (pow_nonneg hm0 36))
    have hleY6 : (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μY n)) ≤ M6 n := by
      have hAYle : AY ≤ Aconst := by dsimp [Aconst]; linarith
      exact hY6.trans (mul_le_mul_of_nonneg_right hAYle (pow_nonneg hm0 54))
    have hleG2 : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n := by
      have hAGle : AGE ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG2.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 18))
    have hleG4 : (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n := by
      have hAGle : AGE ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG4.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 36))
    have hleG6 : (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n := by
      have hAGle : AGE ≤ Aconst := by dsimp [Aconst]; linarith
      exact hG6.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 54))
    exact ⟨hM2nn, hM4nn, hM6nn, hleY2, hleY4, hleY6, hleG2, hleG4, hleG6⟩
  have hd_lower : ∃ d0 : ℝ, 0 < d0 ∧ ∀ᶠ n : ℕ in atTop, d0 ≤ d n := by
    let L : ℝ := Real.sqrt (2 * Slim)
    have hLpos : 0 < L := Real.sqrt_pos.mpr (by positivity)
    refine ⟨L / 2, by positivity, ?_⟩
    have hlt : ∀ᶠ n : ℕ in atTop, L / 2 < d n :=
      (tendsto_order.mp hdlim).1 (L / 2) (by linarith)
    filter_upwards [hlt] with n hn
    exact le_of_lt hn
  have hMnn : ∀ᶠ n : ℕ in atTop, 0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n :=
    Filter.Eventually.of_forall fun n =>
      ⟨mul_nonneg hAconst0 (pow_nonneg (hm0all n) 18),
       mul_nonneg hAconst0 (pow_nonneg (hm0all n) 36),
       mul_nonneg hAconst0 (pow_nonneg (hm0all n) 54)⟩
  have hMpoly : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      M2 n ≤ A * (m n : ℝ) ^ 18 ∧
      M4 n ≤ A * (m n : ℝ) ^ 36 ∧
      M6 n ≤ A * (m n : ℝ) ^ 54 := by
    refine ⟨Aconst, hAconst0, Filter.Eventually.of_forall fun n => ?_⟩
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  have hrep : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0) := by
    intro t
    exact quadRepError_tendsto_zero m d CB M2 M4 M6 t hd_lower
      ⟨1, zero_le_one, hCB_bound⟩ hMnn hm hMpoly
  have hprod := product_quadratic_CDF_tendsto_eventual l B hB
    (fun n => (B n).trace + S n) d hd_event CB hCBnn hCBop μY μG
    h2Y h4Y h6Yint h2G h4G h6G hmeanY hmeanG hsecond
    M2 M4 M6 hmom hrep hGauss x
  rw [standardNormalCDF, ProbabilityTheory.cdf_eq_real]
  refine hprod.congr' ?_
  filter_upwards with n
  have heq := measureReal_Y_quadCDF_eq D (τ := τ n) n (φ n) (hφ n) (B n) (S n) (d n) x
  simpa [B, S, d, μY, μG] using heq.symm

end

end RieszChaos.PathLossMixture

namespace RieszChaos

open MeasureTheory ProbabilityTheory Filter Matrix Set Complex
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- The CLT conclusion of TeX 2441--2448, corrected by the explicit
hypotheses `Φ = D.Φ`, probability of `f_0`, the test-family size bound
`l ≤ C₆ m⁶`, positivity of `T`, and the backward sixth-moment input
`GaussianBackwardTestAdjoint`. -/
def GaussianQuadraticCLTConclusion {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f)
    (m : ℕ → ℕ) (C3 C6 : ℝ) : Prop := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact ∀ (tSeq : ℕ → ℝ) (l : ℕ → ℕ)
    (F : ∀ N : ℕ, GaussPLTestFamily (vlasovMeasure f 0) m C3 N (l N)),
    (∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N ∧ 2 ≤ m N ∧
      (m N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) ∧
      smallTubeStart (m N) ≤ tSeq N ∧
      (l N : ℝ) ≤ C6 * (m N : ℝ) ^ 6) →
    Filter.Tendsto tSeq Filter.atTop (𝓝 0) →
    (∃ Slim : ℝ, 0 < Slim ∧
      Filter.Tendsto (fun N : ℕ =>
        gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N)
          (F N).φ (F N).hφ)) Filter.atTop (𝓝 Slim)) →
    ∀ x : ℝ,
      Filter.Tendsto (fun N : ℕ =>
        let B := gaussPLTubeCovMatrix D (tSeq N) (F N).φ (F N).hφ
        let S := gaussPLMatrixEnergy B
        (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
          {Z : Config N |
            gaussPLQuadraticForm B (gaussPLVectorX Φ (tSeq N) (F N).φ Z) /
              Real.sqrt (2 * S) ≤ x}) Filter.atTop (𝓝 (standardNormalCDF x)) ∧
      Filter.Tendsto (fun N : ℕ =>
        let B := gaussPLTubeCovMatrix D (tSeq N) (F N).φ (F N).hφ
        let S := gaussPLMatrixEnergy B
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            (gaussPLQuadraticForm B
                (gaussPLVectorY D (tSeq N) (F N).φ (F N).hφ Z0) - S) /
              Real.sqrt (2 * S) ≤ x}) Filter.atTop (𝓝 (standardNormalCDF x))

/-- The explicitly strengthened corrected CLT predicate. -/
def GaussianQuadraticCLTCorrected {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f)
    (m : ℕ → ℕ) (C3 C6 : ℝ) : Prop := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact 0 < T ∧ IsProbabilityMeasure (vlasovMeasure f 0) ∧ Φ = D.Φ ∧
    0 ≤ C3 ∧ 0 ≤ C6 ∧ GaussianBackwardTestAdjoint Φ D ∧
    GaussianQuadraticCLTConclusion Φ D m C3 C6

theorem gaussianQuadraticCLTConclusion_proof {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f)
    (hT : 0 < T) [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hΦ : Φ = D.Φ) (m : ℕ → ℕ) (C3 C6 : ℝ)
    (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (hback : GaussianBackwardTestAdjoint Φ D) :
    GaussianQuadraticCLTConclusion Φ D m C3 C6 := by
  classical
  subst hΦ
  intro tSeq l F hF hτ0 hSlim x
  let l' : ℕ → ℕ := fun n => l (n + 1)
  let φ' : ∀ n : ℕ, Fin (l' n) → Phase → ℝ := fun n => (F (n + 1)).φ
  let hφ' : ∀ n : ℕ, ∀ a : Fin (l' n),
      IsCentredTest (vlasovMeasure f 0) (φ' n a) := fun n => (F (n + 1)).hφ
  let horth' : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l' n) => centredTestClass (vlasovMeasure f 0) (φ' n a) (hφ' n a)) :=
    fun n => (F (n + 1)).horth
  let m' : ℕ → ℕ := fun n => m (n + 1)
  let hCb' : ∀ n : ℕ, ∀ a : Fin (l' n), IsCbBound 3 (φ' n a) (C3 * (m' n : ℝ) ^ 6) :=
    fun n => (F (n + 1)).hCb
  let T0 : ℝ := T / 2
  have hT0pos : 0 < T0 := by dsimp [T0]; linarith
  have hT0le : T0 ≤ T := by dsimp [T0]; linarith
  let τ' : ℕ → ℝ := fun n =>
    if 0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T then tSeq (n + 1) else T0
  have hτ_all : ∀ n : ℕ, 0 < τ' n ∧ τ' n ≤ T := by
    intro n
    by_cases hc : 0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T
    · dsimp [τ']; rw [ite_eq_left hc]; exact hc
    · dsimp [τ']; rw [ite_eq_right hc]; exact ⟨hT0pos, hT0le⟩
  have hF_succ : ∀ᶠ n : ℕ in atTop,
      2 ≤ n + 1 ∧ 2 ≤ m (n + 1) ∧
      (m (n + 1) : ℝ) ≤ max 2 (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) ∧
      smallTubeStart (m (n + 1)) ≤ tSeq (n + 1) ∧
      (l (n + 1) : ℝ) ≤ C6 * (m (n + 1) : ℝ) ^ 6 :=
    (tendsto_add_atTop_nat 1).eventually hF
  have hsmallPos : ∀ᶠ N : ℕ in atTop, 0 < tSeq N := by
    filter_upwards [hF] with N hN
    rcases hN with ⟨hN2, hm2, _, hle, _⟩
    have hm1 : 1 ≤ m N := by omega
    exact lt_of_lt_of_le (smallTubeStart_pos hm1) hle
  have htSeq_lt : ∀ᶠ N : ℕ in atTop, tSeq N < T :=
    (tendsto_order.mp hτ0).2 T hT
  have hgood_succ : ∀ᶠ n : ℕ in atTop,
      0 < tSeq (n + 1) ∧ tSeq (n + 1) ≤ T := by
    have hgood : ∀ᶠ N : ℕ in atTop, 0 < tSeq N ∧ tSeq N ≤ T := by
      filter_upwards [hsmallPos, htSeq_lt] with N h1 h2
      exact ⟨h1, le_of_lt h2⟩
    exact (tendsto_add_atTop_nat 1).eventually hgood
  have hτ_eq : ∀ᶠ n : ℕ in atTop, τ' n = tSeq (n + 1) := by
    filter_upwards [hgood_succ] with n hn
    dsimp [τ']
    rw [ite_eq_left hn]
  have hτ0' : Tendsto τ' atTop (𝓝 0) := by
    have hsucc : Tendsto (fun n : ℕ => tSeq (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr hτ0
    refine hsucc.congr' ?_
    filter_upwards [hτ_eq] with n hn
    exact hn.symm
  have hm' : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m' n : ℝ) ∧
      (m' n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) := by
    filter_upwards [hF_succ] with n hn
    rcases hn with ⟨hN2, hm2, hmMax, _, _⟩
    have hx1 : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) := by
      have hbase1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n + 1 by omega)
      have := Real.rpow_le_rpow zero_le_one hbase1 (by norm_num : (0 : ℝ) ≤ 1 / 500)
      simpa using this
    have hmaxle : max (2 : ℝ) (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) ≤
        2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) := by
      rw [max_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hm1 : (1 : ℝ) ≤ (m (n + 1) : ℝ) := by
      exact_mod_cast (show 1 ≤ m (n + 1) by omega)
    exact ⟨hm1, hmMax.trans hmaxle⟩
  have hl' : ∀ᶠ n : ℕ in atTop, (l' n : ℝ) ≤ C6 * (m' n : ℝ) ^ 6 := by
    filter_upwards [hF_succ] with n hn
    rcases hn with ⟨_, _, _, _, hlN⟩
    exact hlN
  rcases hSlim with ⟨Slim, hSlimpos, hStend⟩
  have hStend_succ : Tendsto (fun n : ℕ =>
      gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq (n + 1))
        (F (n + 1)).φ (F (n + 1)).hφ)) atTop (𝓝 Slim) :=
    (tendsto_add_atTop_iff_nat 1).mpr hStend
  have hS' : Tendsto (fun n : ℕ =>
      gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ' n) (φ' n) (hφ' n)))
      atTop (𝓝 Slim) := by
    refine hStend_succ.congr' ?_
    filter_upwards [hτ_eq] with n hn
    simp only [φ']
    rw [hn]
  have hX_n := PathLossMixture.gaussianQuadraticCLTX_core D hT l' φ' hφ' horth' τ'
    (Filter.Eventually.of_forall hτ_all) hτ0' m' C3 C6 hC3 hC6 hm' hCb' hl'
    Slim hSlimpos hS' x
  have hY_n := PathLossMixture.gaussianQuadraticCLTY_core D hT hback l' φ' hφ' horth' τ'
    hτ_all hτ0' m' C3 C6 hC3 hC6 hm' hCb' hl' Slim hSlimpos hS' x
  let FX : ℕ → ℝ := fun N =>
    (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
      {Z : Config N |
        gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (F N).φ (F N).hφ)
          (gaussPLVectorX D.Φ (tSeq N) (F N).φ Z) /
          Real.sqrt (2 * gaussPLMatrixEnergy
            (gaussPLTubeCovMatrix D (tSeq N) (F N).φ (F N).hφ)) ≤ x}
  let FY : ℕ → ℝ := fun N =>
    (initialProductLaw (f 0) N).real
      {Z0 : Config N |
        let B := gaussPLTubeCovMatrix D (tSeq N) (F N).φ (F N).hφ
        let S := gaussPLMatrixEnergy B
        (gaussPLQuadraticForm B (gaussPLVectorY D (tSeq N) (F N).φ (F N).hφ Z0) - S) /
          Real.sqrt (2 * S) ≤ x}
  constructor
  · have hshift : Tendsto (fun n : ℕ => FX (n + 1)) atTop
        (𝓝 (standardNormalCDF x)) := by
      refine hX_n.congr' ?_
      filter_upwards [hτ_eq] with n hn
      simp only [φ', FX]
      rw [hn]
    exact (tendsto_add_atTop_iff_nat 1).mp hshift
  · have hshift : Tendsto (fun n : ℕ => FY (n + 1)) atTop
        (𝓝 (standardNormalCDF x)) := by
      refine hY_n.congr' ?_
      filter_upwards [hτ_eq] with n hn
      simp only [φ', FY]
      rw [hn]
    exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- The corrected CLT predicate follows from the explicit structural
hypotheses and the backward sixth-moment input. -/
theorem gaussianQuadraticCLTCorrected_proof {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f)
    (m : ℕ → ℕ) (C3 C6 : ℝ)
    (hT : 0 < T) [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hΦ : Φ = D.Φ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (hback : GaussianBackwardTestAdjoint Φ D) :
    GaussianQuadraticCLTCorrected Φ D m C3 C6 := by
  exact ⟨hT, inferInstance, hΦ, hC3, hC6, hback,
    gaussianQuadraticCLTConclusion_proof Φ D hT hΦ m C3 C6 hC3 hC6 hback⟩

/-- Under `PathLossProfile` the backward sixth-moment input is discharged by
`gaussianBackwardTestAdjoint_of_profile_eq`, so the corrected CLT is fully
unconditional in the profile data. -/
theorem gaussianQuadraticCLTCorrected_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : Φ = D.Φ)
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) :
    GaussianQuadraticCLTCorrected Φ D m C3 C6 := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    RieszChaos.ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  have hback : GaussianBackwardTestAdjoint Φ D :=
    RieszChaos.ProofsB.gaussianBackwardTestAdjoint_of_profile_eq hbase D hΦ
  exact gaussianQuadraticCLTCorrected_proof Φ D m C3 C6 hbase.hT hΦ hC3 hC6 hback

end

end RieszChaos
