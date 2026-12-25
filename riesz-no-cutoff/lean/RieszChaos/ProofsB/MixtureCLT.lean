module

public import RieszChaos.ProofsB.M2MixCLT
public import RieszChaos.ProofsB.M2MixLaw
public import RieszChaos.ProofsB.M2MixLossAux
public import RieszChaos.ProofsB.CLTPos
public import RieszChaos.ProofsB.GaussianCLTAssembly
public import RieszChaos.ProofsB.GaussianCLTTransfer
public import RieszChaos.ProofsB.QuadRepErrorArithmetic
public import RieszChaos.ProofsB.GaussianCLTMoments
public import RieszChaos.ProofsB.GaussianCLTOperator

/-!
# Quadratic CLT for the mixture reference law

We prove the `X` triangular CLT of the path-loss theorem under the mixture
reference law `Q_s = ((1-N⁻¹)f_s + N⁻¹W)^{⊗N}`.  The proof combines
the mixture law identity `measureReal_X_quadCDF_eq_mixture` with the
convex-combination product replacement bound `integral_pi_convex_weighted_le`
and the Gaussian `X` characteristic-function CLT.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Real Complex
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators
open scoped Matrix.Norms.L2Operator

namespace RieszChaos.PathLossMixture

noncomputable section

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB RieszChaos.ProofsB.Mixture

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- `(empiricalScale n)^2 * sqrt (n+1) = empiricalScale n`. -/
lemma empiricalScale_sq_mul_sqrt (n : ℕ) :
    (empiricalScale n) ^ 2 * Real.sqrt (((n + 1 : ℕ) : ℝ)) = empiricalScale n := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsq : Real.sqrt (((n + 1 : ℕ) : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  dsimp [empiricalScale]
  rw [inv_pow, Real.sq_sqrt hpos.le]
  field_simp [hsq]
  rw [Real.sq_sqrt hpos.le]

/-- `(n+1)^{18/500} * empiricalScale n ≤ 1`. -/
lemma rpow_mul_empiricalScale_le_one (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) ^ ((18 : ℝ) / 500 : ℝ)) * empiricalScale n ≤ 1 := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hbase1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  -- rewrite `empiricalScale n` as `(n+1)^{-1/2}`
  have hemps_eq : empiricalScale n = (((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := by
    have hsqr : Real.sqrt (((n + 1 : ℕ) : ℝ)) = (((n + 1 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.sqrt_eq_rpow _
    dsimp [empiricalScale]
    rw [hsqr, ← Real.rpow_neg hpos.le]
  rw [hemps_eq, ← Real.rpow_add hpos]
  have hexp : (18 : ℝ) / 500 + (-(1 / 2 : ℝ)) ≤ 0 := by norm_num
  have hle := Real.rpow_le_rpow_of_exponent_le hbase1 hexp
  simpa using hle


/-- Quadratic `X` CLT under the mixture reference law, in shifted-index form
(`n+1` particles).  All eventual hypotheses are inherited from the path-loss
assembly; the finite initial segment is patched via the `τ` redefinition. -/
theorem mixtureQuadraticCLTX_core_eventually
    (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    (l : ℕ → ℕ) (φ : ∀ n : ℕ, Fin (l n) → Phase → ℝ)
    (hφ : ∀ n : ℕ, ∀ a : Fin (l n), IsCentredTest (vlasovMeasure f 0) (φ n a))
    (horth : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l n) => centredTestClass (vlasovMeasure f 0) (φ n a) (hφ n a)))
    (τ : ℕ → ℝ) (hτ : ∀ᶠ n : ℕ in atTop, 0 < τ n ∧ τ n ≤ T)
    (hτ0 : Tendsto τ atTop (𝓝 0))
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (hm : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)))
    (hCb : ∀ n : ℕ, ∀ a : Fin (l n), IsCbBound 3 (φ n a) (C3 * (m n : ℝ) ^ 6))
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ C6 * (m n : ℝ) ^ 6)
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ n : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n)))
    (x : ℝ) :
    Tendsto (fun n : ℕ =>
      (referenceLaw f W (n + 1) .mixture (τ n)).real
        {Z : Config (n + 1) |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))
            (gaussPLVectorX D.Φ (τ n) (φ n) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (τ n) (φ n) (hφ n))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  letI hfin : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  -- Patch `τ` on the finite initial segment where it is not in `(0,T]`.
  let T0 : ℝ := T / 2
  have hT0pos : 0 < T0 := by dsimp [T0]; linarith
  have hT0le : T0 ≤ T := by dsimp [T0]; linarith
  let τ' : ℕ → ℝ := fun n =>
    if 0 < τ n ∧ τ n ≤ T then τ n else T0
  have hτ'_all : ∀ n : ℕ, 0 < τ' n ∧ τ' n ≤ T := by
    intro n
    by_cases hc : 0 < τ n ∧ τ n ≤ T
    · dsimp [τ']; rw [ite_eq_left hc]; exact hc
    · dsimp [τ']; rw [ite_eq_right hc]; exact ⟨hT0pos, hT0le⟩
  have hτ'_eq : ∀ᶠ n : ℕ in atTop, τ' n = τ n := by
    filter_upwards [hτ] with n hn
    dsimp [τ']; rw [ite_eq_left hn]
  have hτ'0 : Tendsto τ' atTop (𝓝 0) := by
    refine hτ0.congr' ?_
    filter_upwards [hτ'_eq] with n hn
    exact hn.symm
  have hS0le' : ∀ᶠ n : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (τ' n) (φ n) (hφ n)) := by
    filter_upwards [hS0le, hτ'_eq] with n hn hτe
    simpa [hτe] using hn
  -- Core objects.
  let B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ :=
    fun n => gaussPLTubeCovMatrix D (τ' n) (φ n) (hφ n)
  let hB : ∀ n : ℕ, (B n).IsHermitian :=
    fun n => gaussPLTubeCovMatrix_isHermitian D (τ' n) (φ n) (hφ n)
  let S : ℕ → ℝ := fun n => gaussPLMatrixEnergy (B n)
  let d : ℕ → ℝ := fun n => Real.sqrt (2 * S n)
  let CB : ℕ → ℝ := fun n => ‖B n‖
  let μX : ∀ n : ℕ, Measure (Euc (l n)) := fun n => gaussPLXLaw f (φ n)
  let μW : ∀ n : ℕ, Measure (Euc (l n)) := fun n =>
    (oneParticleMeasure W).map (fun z : Phase => testVec (φ n) (D.Φ 0 (τ' n) z))
  let q : ∀ n : ℕ, Measure (Euc (l n)) := fun n =>
    ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX n +
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW n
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
  -- Probability instances.
  have hprobX : ∀ n : ℕ, IsProbabilityMeasure (μX n) := by
    intro n
    dsimp [μX, gaussPLXLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_testVec (φ n) (hφ n)).aemeasurable).2 inferInstance
  have hprobW : ∀ n : ℕ, IsProbabilityMeasure (μW n) := by
    intro n
    have hτmem : τ' n ∈ profileTimeInterval T :=
      ⟨le_of_lt (hτ'_all n).1, by linarith [(hτ'_all n).2]⟩
    have hΦmeas : Measurable (D.Φ 0 (τ' n)) :=
      (D.frame.pushes_measure_backward (τ' n) hτmem).measurable
    have hLmeas : Measurable (fun z : Phase => testVec (φ n) (D.Φ 0 (τ' n) z)) :=
      (measurable_testVec (φ n) (hφ n)).comp hΦmeas
    dsimp [μW]
    exact (Measure.isProbabilityMeasure_map_iff hLmeas.aemeasurable).2 hW.probability
  have hprobq : ∀ n : ℕ, IsProbabilityMeasure (q n) := by
    intro n
    haveI : IsProbabilityMeasure (μX n) := hprobX n
    haveI : IsProbabilityMeasure (μW n) := hprobW n
    dsimp [q]
    refine isProbabilityMeasure_convex (μ := μX n) (W := μW n)
      (a := 1 - (((n + 1 : ℕ) : ℝ))⁻¹) (b := (((n + 1 : ℕ) : ℝ))⁻¹)
      ?_ ?_ ?_
    · exact one_sub_inv_natCast_nonneg (n + 1)
    · positivity
    · ring
  -- Basic eventual facts.
  have hSpos : ∀ᶠ n : ℕ in atTop, 0 < S n := by
    filter_upwards [hS0le'] with n hn
    dsimp [S]
    linarith
  have hd_event : ∀ᶠ n : ℕ in atTop, 0 < d n := by
    filter_upwards [hSpos] with n hn
    dsimp [d]
    rw [Real.sqrt_pos]
    positivity
  have hd_lower : ∃ d0 : ℝ, 0 < d0 ∧ ∀ᶠ n : ℕ in atTop, d0 ≤ d n := by
    refine ⟨Real.sqrt (2 * S0), Real.sqrt_pos.mpr (by positivity), ?_⟩
    filter_upwards [hS0le'] with n hn
    dsimp [d, S]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hCB_tend : Tendsto CB atTop (𝓝 0) := by
    dsimp [CB, B]
    exact tendsto_tubeCovMatrix_norm_zero D hT
      (Filter.Eventually.of_forall hτ'_all) hτ'0 φ hφ horth
  have hCB_bound : ∀ᶠ n : ℕ in atTop, 0 ≤ CB n ∧ CB n ≤ 1 := by
    filter_upwards [(tendsto_order.mp hCB_tend).2 1 zero_lt_one] with n hn
    exact ⟨by dsimp [CB]; exact norm_nonneg _, le_of_lt hn⟩
  have hCBnn : ∀ n : ℕ, 0 ≤ CB n := fun n => by dsimp [CB]; exact norm_nonneg _
  have hCBop : ∀ n : ℕ, ∀ y : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) y‖ ≤ CB n * ‖y‖ :=
    fun n y => toEuclideanCLM_norm_le_of_matrix_norm (B n) y
  -- Standard Gaussian characteristic function for the matrix `B n`.
  have hstd_hsum : Tendsto (fun n : ℕ =>
      (∑ i : Fin (l n), ((hB n).eigenvalues i) ^ 2) / (d n) ^ 2)
      atTop (𝓝 (1 / 2)) := by
    refine stdGaussian_hsum_eventually_pos l B hB hSpos d ?_
    filter_upwards with n
    rfl
  have hstd_hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε := by
    intro ε hε
    dsimp [hB, B]
    exact eventually_abs_eigenvalue_tubeCovMatrix_le D hT
      (Filter.Eventually.of_forall hτ'_all) hτ'0 φ hφ horth hε
  have hstd_hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (l n), |(hB n).eigenvalues i| ≤ ε * d n :=
    stdGaussian_hmax_of_eventually_pos l B hB d hd_lower hstd_hev
  have hGauss_std_char : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) =>
        stdGaussian (Euc (l n)))).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) ((B n).trace) (d n)
            (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    intro t
    exact hGauss_std l B hB d hd_event hstd_hsum hstd_hmax t
  -- Integrability and moment bounds for the Gaussian `X` one-particle law.
  have hAtest0 : ∀ n : ℕ, 0 ≤ C3 * (m n : ℝ) ^ 6 := by
    intro n
    exact mul_nonneg hC3 (pow_nonneg (hm0all n) 6)
  have h2Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n)
      (hAtest0 n) (hCb n) 1).1
    simpa [μX] using h
  have h4Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n)
      (hAtest0 n) (hCb n) 2).1
    simpa [μX] using h
  have h6Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μX n) := by
    intro n
    have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n)
      (hAtest0 n) (hCb n) 3).1
    simpa [μX] using h
  have h2G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2)
      (stdGaussian (Euc (l n))) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 1 (by norm_num)).1
    simpa using h
  have h4G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4)
      (stdGaussian (Euc (l n))) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 2 (by norm_num)).1
    simpa using h
  have h6G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6)
      (stdGaussian (Euc (l n))) := by
    intro n
    have h := (stdGaussian_norm_pow2_moments (l := l n) 3 (by norm_num)).1
    simpa using h
  have hmeanZ : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μX n) = 0 :=
    fun n a => gaussPLXLaw_integral_coord_zero (φ n) (hφ n) a
  have hmeanG : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(stdGaussian (Euc (l n))) = 0 :=
    fun n a => stdGaussian_integral_coord_zero (l n) a
  have hsecond : ∀ n : ℕ, ∀ a b : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μX n) =
        ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(stdGaussian (Euc (l n))) :=
    fun n a b => gaussPLXLaw_cov_eq_stdGaussian (f := f) (φ n) (hφ n) (horth n) a b
  have hmom : ∀ᶠ n : ℕ in atTop,
      0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μX n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μX n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μX n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(stdGaussian (Euc (l n)))) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(stdGaussian (Euc (l n)))) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(stdGaussian (Euc (l n)))) ≤ M6 n := by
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
    have hAXle : AX ≤ Aconst := by dsimp [Aconst]; linarith
    have hAGle : AG ≤ Aconst := by dsimp [Aconst]; linarith
    refine ⟨hM2nn, hM4nn, hM6nn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hX2.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 18))
    · exact hX4.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 36))
    · exact hX6.trans (mul_le_mul_of_nonneg_right hAXle (pow_nonneg hm0 54))
    · exact hG2.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 18))
    · exact hG4.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 36))
    · exact hG6.trans (mul_le_mul_of_nonneg_right hAGle (pow_nonneg hm0 54))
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
  -- Characteristic functions of the Gaussian `X` product measures converge.
  have hXchar : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μX n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) ((B n).trace) (d n)
            (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    intro t
    exact charFun_quadU_product_tendsto_eventual l B hB (fun n => (B n).trace) d
      hd_event CB hCBnn hCBop μX (fun n => stdGaussian (Euc (l n)))
      h2Z h4Z h6Z h2G h4G h6G hmeanZ hmeanG hsecond
      M2 M4 M6 hmom hrep (fun s => hGauss_std_char s) t
  -- Now compare the mixture product law with the `X` product law.
  have htail : ∀ᶠ n : ℕ in atTop,
      0 < τ' n ∧ τ' n ≤ T ∧
      (1 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) ∧
      (l n : ℝ) ≤ C6 * (m n : ℝ) ^ 6 ∧
      S0 ≤ S n := by
    filter_upwards [Filter.Eventually.of_forall hτ'_all, hm, hl, hS0le'] with n h1 h2 h3 h4
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3, h4⟩
  -- The pushed-forward mixture and Gaussian `X` quadratic-form measures.
  let g : ∀ n : ℕ, (Fin (n + 1) → Euc (l n)) → ℝ := fun n X =>
    quadU (B n) ((B n).trace) (d n) (sumNorm_v3 n (empiricalScale n) X)
  let νmix : ∀ n : ℕ, Measure ℝ := fun n =>
    (Measure.pi (fun _ : Fin (n + 1) => q n)).map (g n)
  let νX : ∀ n : ℕ, Measure ℝ := fun n =>
    (Measure.pi (fun _ : Fin (n + 1) => μX n)).map (g n)
  have hg_meas : ∀ n : ℕ, Measurable (g n) := by
    intro n
    have hc : Continuous (g n) := by
      dsimp [g]; unfold quadU matQuad sumNorm_v3; fun_prop
    exact hc.measurable
  have hνmix_prob : ∀ n : ℕ, IsProbabilityMeasure (νmix n) := by
    intro n
    haveI : IsProbabilityMeasure (q n) := hprobq n
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin (n + 1) => q n)) := inferInstance
    dsimp [νmix]
    exact (Measure.isProbabilityMeasure_map_iff (hg_meas n).aemeasurable).2 inferInstance
  have hνX_prob : ∀ n : ℕ, IsProbabilityMeasure (νX n) := by
    intro n
    haveI : IsProbabilityMeasure (μX n) := hprobX n
    haveI : IsProbabilityMeasure (Measure.pi (fun _ : Fin (n + 1) => μX n)) := inferInstance
    dsimp [νX]
    exact (Measure.isProbabilityMeasure_map_iff (hg_meas n).aemeasurable).2 inferInstance
  haveI : ∀ n : ℕ, IsProbabilityMeasure (νmix n) := hνmix_prob
  haveI : ∀ n : ℕ, IsProbabilityMeasure (νX n) := hνX_prob
  -- Difference of characteristic functions between the mixture product and
  -- the pure `X` product tends to zero, via the weighted convex product bound.
  have hdiff_tend : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun (νmix n) t - charFun (νX n) t) atTop (𝓝 0) := by
    intro t
    let M2n : ℕ → ℝ := fun n => (l n : ℝ) * (C3 * (m n : ℝ) ^ 6) ^ 2 + 1
    let err : ℕ → ℝ := fun n =>
      16 * (|t| * ‖B n‖ / d n) * (empiricalScale n) ^ 2 *
        Real.sqrt (((n + 1 : ℕ) : ℝ)) * M2n n
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      have hd0pos : 0 < Real.sqrt (2 * S0) := Real.sqrt_pos.mpr (by positivity)
      let C0 : ℝ := 16 * |t| / Real.sqrt (2 * S0) * (Aconst * 2 ^ 18 + 1)
      have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
      have hbound : ∀ᶠ n : ℕ in atTop, 0 ≤ err n ∧ err n ≤ C0 * ‖B n‖ := by
        filter_upwards [htail, hd_event] with n hn hdn
        rcases hn with ⟨hτn0, hτnT, hm1, hm2, hln, hSn⟩
        have hemps_nn : 0 ≤ empiricalScale n := empiricalScale_nonneg n
        have hd0n : Real.sqrt (2 * S0) ≤ d n := by
          dsimp [d, S]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hinv_d : 1 / d n ≤ 1 / Real.sqrt (2 * S0) :=
          one_div_le_one_div_of_le hd0pos hd0n
        have hM2n_le : M2n n ≤ Aconst * (m n : ℝ) ^ 18 + 1 := by
          dsimp [M2n]
          have hA2 : (C3 * (m n : ℝ) ^ 6) ^ 2 = C3 ^ 2 * (m n : ℝ) ^ 12 := by
            ring_nf
          have hml : (l n : ℝ) * (C3 * (m n : ℝ) ^ 6) ^ 2 ≤
              C6 * (m n : ℝ) ^ 6 * (C3 ^ 2 * (m n : ℝ) ^ 12) := by
            rw [hA2]
            exact mul_le_mul_of_nonneg_right hln
              (mul_nonneg (sq_nonneg C3) (pow_nonneg (hm0all n) 12))
          have hC6C3 : C6 * (m n : ℝ) ^ 6 * (C3 ^ 2 * (m n : ℝ) ^ 12) =
              (C6 * C3 ^ 2) * (m n : ℝ) ^ 18 := by ring
          have hle : C6 * C3 ^ 2 ≤ Aconst := by
            have h1 : C6 * C3 ^ 2 ≤ gaussPLXPolyConst C3 C6 := by
              dsimp [gaussPLXPolyConst]
              have hK1 : 1 ≤ 1 + C6 * C3 ^ 2 := by
                have := mul_nonneg hC6 (sq_nonneg C3); linarith
              have hx : 1 + C6 * C3 ^ 2 ≤ (1 + C6 * C3 ^ 2) ^ 3 := by
                have := pow_le_pow_right₀ hK1 (show (1 : ℕ) ≤ 3 by norm_num)
                simpa using this
              calc C6 * C3 ^ 2 ≤ 1 + C6 * C3 ^ 2 := by linarith
                _ ≤ gaussPLXPolyConst C3 C6 := by
                  dsimp [gaussPLXPolyConst]; exact hx
            have h2 : gaussPLXPolyConst C3 C6 ≤ Aconst := by
              dsimp [Aconst]; linarith [hAG0]
            exact h1.trans h2
          have hpoly : (C6 * C3 ^ 2) * (m n : ℝ) ^ 18 ≤ Aconst * (m n : ℝ) ^ 18 :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg (hm0all n) 18)
          calc (l n : ℝ) * (C3 * (m n : ℝ) ^ 6) ^ 2 + 1
              ≤ C6 * (m n : ℝ) ^ 6 * (C3 ^ 2 * (m n : ℝ) ^ 12) + 1 := by
                linarith [hml]
            _ = (C6 * C3 ^ 2) * (m n : ℝ) ^ 18 + 1 := by rw [hC6C3]
            _ ≤ Aconst * (m n : ℝ) ^ 18 + 1 := by linarith [hpoly]
        have hm18_le : (m n : ℝ) ^ 18 ≤
            2 ^ 18 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) ^ 18 := by
          have hpow : (m n : ℝ) ^ 18 ≤
              (2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ))) ^ 18 :=
            pow_le_pow_left₀ (hm0all n) hm2 18
          simpa [mul_pow] using hpow
        have hemps_le_one : empiricalScale n ≤ 1 := by
          have hbase1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
          have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ)) :=
            Real.one_le_sqrt.mpr hbase1
          dsimp [empiricalScale]
          exact inv_le_one_of_one_le₀ hsqrt_ge1
        have hprod_le : empiricalScale n * M2n n ≤ Aconst * 2 ^ 18 + 1 := by
          have hpow_em : (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) ^ 18 *
              empiricalScale n = (((n + 1 : ℕ) : ℝ) ^ (18 / 500 : ℝ)) *
                empiricalScale n := by
            rw [← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) 18,
              ← Real.rpow_mul (by positivity)]
            congr 1; norm_num
          have hA_nonneg : 0 ≤ Aconst := hAconst0
          calc empiricalScale n * M2n n
              ≤ empiricalScale n * (Aconst * (m n : ℝ) ^ 18 + 1) := by
                gcongr
            _ = Aconst * ((m n : ℝ) ^ 18 * empiricalScale n) + empiricalScale n := by ring
            _ ≤ Aconst * (2 ^ 18 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) ^ 18 *
                  empiricalScale n) + 1 := by
                gcongr
            _ = Aconst * 2 ^ 18 * ((((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) ^ 18 *
                  empiricalScale n) + 1 := by ring
            _ = Aconst * 2 ^ 18 * ((((n + 1 : ℕ) : ℝ) ^ (18 / 500 : ℝ)) *
                  empiricalScale n) + 1 := by rw [hpow_em]
            _ ≤ Aconst * 2 ^ 18 * 1 + 1 := by
                gcongr
                exact rpow_mul_empiricalScale_le_one n
            _ = Aconst * 2 ^ 18 + 1 := by ring
        have hEB_nonneg : 0 ≤ ‖B n‖ := norm_nonneg _
        have hM2nonneg : 0 ≤ M2n n := by
          dsimp [M2n]
          positivity
        have herr_eq : err n = 16 * (|t| * ‖B n‖ / d n) * empiricalScale n * M2n n := by
          calc err n = 16 * (|t| * ‖B n‖ / d n) *
                ((empiricalScale n) ^ 2 * Real.sqrt (((n + 1 : ℕ) : ℝ))) * M2n n := by
                dsimp [err]; ring
            _ = 16 * (|t| * ‖B n‖ / d n) * empiricalScale n * M2n n := by
                rw [empiricalScale_sq_mul_sqrt n]
        have hstep : err n ≤ (16 * |t| / Real.sqrt (2 * S0) *
            (Aconst * 2 ^ 18 + 1)) * ‖B n‖ := by
          rw [herr_eq]
          have h1 : |t| * ‖B n‖ / d n ≤ |t| * ‖B n‖ * (1 / Real.sqrt (2 * S0)) := by
            rw [div_eq_mul_inv]
            have hθ : 0 ≤ |t| * ‖B n‖ := mul_nonneg (abs_nonneg t) hEB_nonneg
            calc |t| * ‖B n‖ * (d n)⁻¹
                ≤ |t| * ‖B n‖ * (Real.sqrt (2 * S0))⁻¹ := by
                  gcongr
              _ = |t| * ‖B n‖ * (1 / Real.sqrt (2 * S0)) := by rw [one_div]
          have h2 : empiricalScale n * M2n n ≤ Aconst * 2 ^ 18 + 1 := hprod_le
          have h3 : 0 ≤ |t| := abs_nonneg t
          have h4 : 0 ≤ Aconst * 2 ^ 18 + 1 := by positivity
          calc 16 * (|t| * ‖B n‖ / d n) * empiricalScale n * M2n n
              = 16 * (|t| * ‖B n‖ / d n) * (empiricalScale n * M2n n) := by ring
            _ ≤ 16 * (|t| * ‖B n‖ * (1 / Real.sqrt (2 * S0))) * (Aconst * 2 ^ 18 + 1) := by
                have hA := mul_le_mul h1 h2 (by positivity : (0:ℝ) ≤ empiricalScale n * M2n n)
                  (by positivity : (0:ℝ) ≤ |t| * ‖B n‖ * (1 / Real.sqrt (2 * S0)))
                have := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 16)
                simpa [mul_assoc] using this
            _ = (16 * |t| / Real.sqrt (2 * S0) * (Aconst * 2 ^ 18 + 1)) * ‖B n‖ := by ring
        exact ⟨by rw [herr_eq]; positivity, hstep⟩
      have hlim : Tendsto (fun n : ℕ => C0 * ‖B n‖) atTop (𝓝 0) := by
        have := hCB_tend.const_mul C0
        simpa [CB] using this
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards [hbound] with n hn; exact hn.1
      · filter_upwards [hbound] with n hn; exact hn.2
    -- Weighted replacement bound for cos and sin at each n.
    have hweighted : ∀ᶠ n : ℕ in atTop,
        |(∫ x : Fin (n + 1) → Euc (l n),
            Real.cos (t * g n x) ∂(Measure.pi (fun _ : Fin (n + 1) => q n))) -
          (∫ x : Fin (n + 1) → Euc (l n),
            Real.cos (t * g n x) ∂(Measure.pi (fun _ : Fin (n + 1) => μX n)))| ≤ err n ∧
        |(∫ x : Fin (n + 1) → Euc (l n),
            Real.sin (t * g n x) ∂(Measure.pi (fun _ : Fin (n + 1) => q n))) -
          (∫ x : Fin (n + 1) → Euc (l n),
            Real.sin (t * g n x) ∂(Measure.pi (fun _ : Fin (n + 1) => μX n)))| ≤ err n := by
      filter_upwards [htail, hd_event, eventually_ge_atTop (1 : ℕ)] with n hn hdn hn1
      rcases hn with ⟨hτn0, hτnT, hm1, hm2, hln, hSn⟩
      haveI : IsProbabilityMeasure (μX n) := hprobX n
      haveI : IsProbabilityMeasure (μW n) := hprobW n
      have hτmem : τ' n ∈ profileTimeInterval T :=
        ⟨le_of_lt hτn0, by linarith⟩
      have hμX2 : Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μX n) := h2Z n
      have hW2data := mixtureWLaw_second_moment_le (W := W) D hτmem (φ n) (hφ n)
        (A := C3 * (m n : ℝ) ^ 6) (hAtest0 n) (hCb n) hW.probability
      have hμW2 : Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μW n) := by
        simpa [μW] using hW2data.1
      have hμW2le : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μW n)) ≤
          (l n : ℝ) * (C3 * (m n : ℝ) ^ 6) ^ 2 := by
        simpa [μW] using hW2data.2
      have hμX2le : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μX n)) ≤
          (l n : ℝ) * (C3 * (m n : ℝ) ^ 6) ^ 2 := by
        have h := (gaussPLXLaw_norm_pow_le (f := f) (φ n) (hφ n)
          (hAtest0 n) (hCb n) 1).2
        simpa [μX, pow_one] using h
      have hM2n0 : 0 ≤ M2n n := by dsimp [M2n]; positivity
      have hμX2le' : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μX n)) ≤ M2n n := by
        dsimp [M2n]; linarith
      have hμW2le' : (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μW n)) ≤ M2n n := by
        dsimp [M2n]; linarith
      have hμmean : (∫ z : Euc (l n), z ∂(μX n)) = 0 :=
        gaussPLXLaw_mean_zero (f := f) (φ n) (hφ n)
      let fc : Euc (l n) → ℝ := fun y => Real.cos (t * quadU (B n) ((B n).trace) (d n) y)
      let fs : Euc (l n) → ℝ := fun y => Real.sin (t * quadU (B n) ((B n).trace) (d n) y)
      have hq_cont : Continuous (fun y : Euc (l n) =>
          quadU (B n) ((B n).trace) (d n) y) := by
        unfold quadU matQuad; fun_prop
      have hfc_cont : Continuous fc := Real.continuous_cos.comp (continuous_const.mul hq_cont)
      have hfs_cont : Continuous fs := Real.continuous_sin.comp (continuous_const.mul hq_cont)
      have hfc_bdd : ∀ y, |fc y| ≤ 1 := fun y => Real.abs_cos_le_one _
      have hfs_bdd : ∀ y, |fs y| ≤ 1 := fun y => Real.abs_sin_le_one _
      obtain ⟨hKnn, hK_lip⟩ := cos_quadU_lipschitz (B n) ((B n).trace) (d n) t hdn
      obtain ⟨hKnnS, hK_lipS⟩ := sin_quadU_lipschitz (B n) ((B n).trace) (d n) t hdn
      have hcos := integral_pi_convex_weighted_le (l := l n) (n := n)
        hn1 (μ := μX n) (ν := μW n)
        hμmean hμX2 hμW2 hM2n0 hμX2le' hμW2le' hfc_cont hfc_bdd hKnn hK_lip
        (s := empiricalScale n) (empiricalScale_nonneg n)
      have hsin := integral_pi_convex_weighted_le (l := l n) (n := n)
        hn1 (μ := μX n) (ν := μW n)
        hμmean hμX2 hμW2 hM2n0 hμX2le' hμW2le' hfs_cont hfs_bdd hKnnS hK_lipS
        (s := empiricalScale n) (empiricalScale_nonneg n)
      have hq_eq : (fun _ : Fin (n + 1) =>
          ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX n +
            ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW n) =
          fun _ : Fin (n + 1) => q n := rfl
      have hfc_eq : (fun x : Fin (n + 1) → Euc (l n) => fc (sumNorm_v3 n (empiricalScale n) x)) =
          fun x => Real.cos (t * g n x) := by
        funext x; simp [fc, g]
      have hfs_eq : (fun x : Fin (n + 1) → Euc (l n) => fs (sumNorm_v3 n (empiricalScale n) x)) =
          fun x => Real.sin (t * g n x) := by
        funext x; simp [fs, g]
      rw [hq_eq] at hcos hsin
      rw [hfc_eq] at hcos
      rw [hfs_eq] at hsin
      exact ⟨hcos, hsin⟩
    -- Characteristic-function norm difference is controlled by 2 * err.
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
      (by simpa using herr_tend.const_mul 2)
    filter_upwards [hweighted] with n hn
    have hchar_mix : charFun (νmix n) t =
        (realCosInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t : ℂ) +
          Complex.I * (realSinInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t : ℂ) := by
      dsimp [νmix]
      exact charFun_real_map_eq_integrals (μ := Measure.pi (fun _ : Fin (n + 1) => q n))
        (g := g n) (hg_meas n).aemeasurable t
    have hchar_X : charFun (νX n) t =
        (realCosInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℂ) +
          Complex.I * (realSinInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℂ) := by
      dsimp [νX]
      exact charFun_real_map_eq_integrals (μ := Measure.pi (fun _ : Fin (n + 1) => μX n))
        (g := g n) (hg_meas n).aemeasurable t
    have hCos := hn.1
    have hSin := hn.2
    rw [hchar_mix, hchar_X]
    have hdiff_eq :
        ((realCosInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t : ℂ) +
            Complex.I * (realSinInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t : ℂ)) -
          ((realCosInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℂ) +
            Complex.I * (realSinInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℂ)) =
        ((realCosInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t -
          realCosInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℝ) : ℂ) +
          Complex.I * ((realSinInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t -
            realSinInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff_eq]
    calc ‖((realCosInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t -
            realCosInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℝ) : ℂ) +
          Complex.I * ((realSinInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t -
            realSinInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℝ) : ℂ)‖
        ≤ ‖((realCosInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t -
            realCosInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℝ) : ℂ)‖ +
          ‖Complex.I * ((realSinInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t -
            realSinInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |realCosInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t -
            realCosInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t| +
          |realSinInt (Measure.pi (fun _ : Fin (n + 1) => q n)) (g n) t -
            realSinInt (Measure.pi (fun _ : Fin (n + 1) => μX n)) (g n) t| := by
          congr 1
          · rw [Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ err n + err n := add_le_add hCos hSin
      _ = 2 * err n := by ring
  -- Characteristic functions of the mixture product law converge to the Gaussian.
  have hmix_char : ∀ t : ℝ, Tendsto (fun n : ℕ => charFun (νmix n) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
    intro t
    have hX := hXchar t
    have hX' : Tendsto (fun n : ℕ => charFun (νX n) t)
        atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
      simpa [νX, g] using hX
    have hsum := (hdiff_tend t).add hX'
    have hval : cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)) = charFun (gaussianReal 0 1) t := by
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rw [hval] at hsum
    simpa [sub_add_cancel] using hsum
  -- Lévy continuity: CDFs of the mixture product laws converge.
  have hCDFmix : Tendsto (fun n : ℕ => (νmix n).real (Set.Iic x))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
    have : NullSingletonClass (gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
    exact RieszChaos.ProofsB.tendsto_real_Iic_of_tendsto_charFun hmix_char x
  -- Relate these CDFs to the mixture reference law.
  have hCDFref' : Tendsto (fun n : ℕ =>
      (referenceLaw f W (n + 1) .mixture (τ' n)).real
        {Z : Config (n + 1) |
          gaussPLQuadraticForm (B n) (gaussPLVectorX D.Φ (τ' n) (φ n) Z) / d n ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
    rw [standardNormalCDF_eq_real]
    refine hCDFmix.congr' ?_
    filter_upwards with n
    have hτmem : τ' n ∈ profileTimeInterval T :=
      ⟨le_of_lt (hτ'_all n).1, by linarith [(hτ'_all n).2]⟩
    have heq := measureReal_X_quadCDF_eq_mixture (f := f) hbase D hW hτmem n
      (φ n) (hφ n) (B n) (d n) x
    simpa [νmix, g, B, S, d, q] using heq.symm
  -- Replace `τ'` by `τ` eventually.
  refine hCDFref'.congr' ?_
  filter_upwards [hτ'_eq] with n hn
  simp only [B, S, d, hn]

/-- Fixed-threshold mixture `X` CLT along an arbitrary sequence of times and
test families, with a positive lower bound on the tube energy. -/
theorem mixtureQuadraticCLTX_general
    (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {Mbound : ℝ} (hW : IsReferenceMixtureDensity W Mbound)
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (tSeq : ℕ → ℝ) (l : ℕ → ℕ)
    (φ : ∀ N : ℕ, Fin (l N) → Phase → ℝ)
    (hφ : ∀ N : ℕ, ∀ a : Fin (l N), IsCentredTest (vlasovMeasure f 0) (φ N a))
    (horth : ∀ N : ℕ, Orthonormal ℝ
      (fun a : Fin (l N) => centredTestClass (vlasovMeasure f 0) (φ N a) (hφ N a)))
    (hCb : ∀ N : ℕ, ∀ a : Fin (l N), IsCbBound 3 (φ N a) (C3 * (m N : ℝ) ^ 6))
    (hl : ∀ᶠ N : ℕ in atTop, (l N : ℝ) ≤ C6 * (m N : ℝ) ^ 6)
    (hτ : ∀ᶠ N : ℕ in atTop, 0 < tSeq N ∧ tSeq N ≤ T)
    (hτ0 : Tendsto tSeq atTop (𝓝 0))
    (hm : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ (m N : ℝ) ∧ (m N : ℝ) ≤ 2 * ((N : ℝ) ^ (1 / 500 : ℝ)))
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ N : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)))
    (x : ℝ) :
    Tendsto (fun N : ℕ =>
      (referenceLaw f W N .mixture (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  let l' : ℕ → ℕ := fun n => l (n + 1)
  let φ' : ∀ n : ℕ, Fin (l' n) → Phase → ℝ := fun n => φ (n + 1)
  let hφ' : ∀ n : ℕ, ∀ a : Fin (l' n), IsCentredTest (vlasovMeasure f 0) (φ' n a) :=
    fun n => hφ (n + 1)
  let horth' : ∀ n : ℕ, Orthonormal ℝ
      (fun a : Fin (l' n) => centredTestClass (vlasovMeasure f 0) (φ' n a) (hφ' n a)) :=
    fun n => horth (n + 1)
  let τ' : ℕ → ℝ := fun n => tSeq (n + 1)
  let m' : ℕ → ℕ := fun n => m (n + 1)
  have hτ'_event : ∀ᶠ n : ℕ in atTop, 0 < τ' n ∧ τ' n ≤ T :=
    (tendsto_add_atTop_nat 1).eventually hτ
  have hτ'0 : Tendsto τ' atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hτ0
  have hm' : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m' n : ℝ) ∧
        (m' n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (1 / 500 : ℝ)) :=
    (tendsto_add_atTop_nat 1).eventually hm
  have hCb' : ∀ n : ℕ, ∀ a : Fin (l' n),
      IsCbBound 3 (φ' n a) (C3 * (m' n : ℝ) ^ 6) := fun n => hCb (n + 1)
  have hl' : ∀ᶠ n : ℕ in atTop, (l' n : ℝ) ≤ C6 * (m' n : ℝ) ^ 6 :=
    (tendsto_add_atTop_nat 1).eventually hl
  have hS0le' : ∀ᶠ n : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (τ' n) (φ' n) (hφ' n)) :=
    (tendsto_add_atTop_nat 1).eventually hS0le
  have hcore := mixtureQuadraticCLTX_core_eventually hbase D hT hW l' φ' hφ' horth'
    τ' hτ'_event hτ'0 m' C3 C6 hC3 hC6 hm' hCb' hl' S0 hS0 hS0le' x
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine hcore.congr' ?_
  filter_upwards with n
  rfl

end

end RieszChaos.PathLossMixture
