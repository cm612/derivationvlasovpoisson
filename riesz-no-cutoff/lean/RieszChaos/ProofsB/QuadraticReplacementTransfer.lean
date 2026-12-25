module

public import RieszChaos.ProofsB.QuadraticReplacementBound
public import RieszChaos.ProofsB.GaussianChi2CLT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Real Complex
open scoped InnerProductSpace RealInnerProductSpace NNReal Topology

namespace RieszChaos.PathLossMixture

noncomputable section

open RieszChaos.ProofsB

variable {l : ℕ}

/-- The empirical normalisation `s = (n+1)^{-1/2}` for `n+1` particles. -/
noncomputable def empiricalScale (n : ℕ) : ℝ :=
  (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹

lemma empiricalScale_nonneg (n : ℕ) : 0 ≤ empiricalScale n := by
  unfold empiricalScale
  positivity

lemma empiricalScale_sq (n : ℕ) : (empiricalScale n) ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  unfold empiricalScale
  rw [inv_pow, Real.sq_sqrt (by positivity)]

noncomputable def realCosInt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (t : ℝ) : ℝ :=
  ∫ x : α, Real.cos (t * g x) ∂μ

noncomputable def realSinInt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (t : ℝ) : ℝ :=
  ∫ x : α, Real.sin (t * g x) ∂μ

lemma charFun_real_map_eq_integrals {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : AEMeasurable g μ) (t : ℝ) :
    charFun (μ.map g) t =
      (realCosInt μ g t : ℂ) + Complex.I * (realSinInt μ g t : ℂ) := by
  rw [charFun_map_real hg t]
  have hgasm : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
  have hcosreal_asm : AEStronglyMeasurable (fun x : α => Real.cos (t * g x)) μ :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hgasm
  have hsinreal_asm : AEStronglyMeasurable (fun x : α => Real.sin (t * g x)) μ :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hgasm
  have hcos_real_int : Integrable (fun x : α => Real.cos (t * g x)) μ :=
    integrable_of_abs_le_v3 hcosreal_asm 1 (fun x => Real.abs_cos_le_one (t * g x))
  have hsin_real_int : Integrable (fun x : α => Real.sin (t * g x)) μ :=
    integrable_of_abs_le_v3 hsinreal_asm 1 (fun x => Real.abs_sin_le_one (t * g x))
  have hcos_asm : AEStronglyMeasurable (fun x : α => ((Real.cos (t * g x) : ℝ) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).comp_aestronglyMeasurable hgasm
  have hsin_asm : AEStronglyMeasurable (fun x : α => ((Real.sin (t * g x) : ℝ) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).comp_aestronglyMeasurable hgasm
  have hcos_int : Integrable (fun x : α => ((Real.cos (t * g x) : ℝ) : ℂ)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hcos_asm ?_
    filter_upwards with x
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one (t * g x)
  have hsin_int : Integrable (fun x : α => ((Real.sin (t * g x) : ℝ) : ℂ)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hsin_asm ?_
    filter_upwards with x
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one (t * g x)
  have hcexp : ∀ x : α, cexp (((t * g x : ℝ) : ℂ) * I) =
      ((Real.cos (t * g x) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (t * g x) : ℝ) : ℂ) := by
    intro x
    rw [Complex.exp_ofReal_mul_I]
    ring
  simp_rw [hcexp]
  rw [integral_add hcos_int (hsin_int.const_mul Complex.I), integral_const_mul]
  have hcos_cast : (∫ x : α, ((Real.cos (t * g x) : ℝ) : ℂ) ∂μ) =
      (realCosInt μ g t : ℂ) := by
    simpa [realCosInt] using (Complex.ofRealCLM.integral_comp_comm hcos_real_int)
  have hsin_cast : (∫ x : α, ((Real.sin (t * g x) : ℝ) : ℂ) ∂μ) =
      (realSinInt μ g t : ℂ) := by
    simpa [realSinInt] using (Complex.ofRealCLM.integral_comp_comm hsin_real_int)
  rw [hcos_cast, hsin_cast]

/-- Explicit `n`-dependent replacement error bound appearing in
`cos_quadratic_replacement_bound`/`sin_quadratic_replacement_bound`. -/
noncomputable def quadRepError (n : ℕ) (s : ℝ) (d CB M2 M4 M6 t : ℝ) : ℝ :=
  ((n : ℝ) + 1) *
    (2 * ((8 * |t| ^ 3 * CB ^ 3 / d ^ 3) *
        (4 * (((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)) *
            (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6)) +
      (12 * t ^ 2 * CB ^ 2 / d ^ 2) *
        (((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)) *
            (M4 ^ (3 / 4 : ℝ) * s ^ 3) + M4 * s ^ 4)))

/-- Replacement transfer for characteristic functions of normalised quadratic
forms along `n+1`-particle product measures. -/
theorem charFun_quadU_product_tendsto
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (c d : ℕ → ℝ) (hd : ∀ n : ℕ, 0 < d n)
    (CB : ℕ → ℝ) (hCBnn : ∀ n, 0 ≤ CB n)
    (hCBop : ∀ n, ∀ x : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) x‖ ≤ CB n * ‖x‖)
    (μZ μG : ∀ n : ℕ, Measure (Euc (l n)))
    [∀ n, IsProbabilityMeasure (μZ n)] [∀ n, IsProbabilityMeasure (μG n)]
    (h2Z : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μZ n))
    (h2G : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μG n))
    (h4Z : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μZ n))
    (h4G : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μG n))
    (h6Z : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μZ n))
    (h6G : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μG n))
    (hmeanZ : ∀ n, ∀ a : Fin (l n), ∫ z : Euc (l n), z a ∂(μZ n) = 0)
    (hmeanG : ∀ n, ∀ a : Fin (l n), ∫ z : Euc (l n), z a ∂(μG n) = 0)
    (hsecond : ∀ n (a b : Fin (l n)),
      ∫ z : Euc (l n), z a * z b ∂(μZ n) = ∫ z : Euc (l n), z a * z b ∂(μG n))
    (M2 M4 M6 : ℕ → ℝ)
    (hM2nn : ∀ n, 0 ≤ M2 n) (hM4nn : ∀ n, 0 ≤ M4 n) (hM6nn : ∀ n, 0 ≤ M6 n)
    (hM2Z : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) ≤ M2 n)
    (hM4Z : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) ≤ M4 n)
    (hM6Z : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) ≤ M6 n)
    (hM2G : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n)
    (hM4G : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n)
    (hM6G : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n)
    (t : ℝ)
    (hrep : Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0))
    (hGauss : Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ))))) :
    Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μZ n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
  classical
  let Z : ℕ → Measure ℝ := fun n =>
    (Measure.pi (fun _ : Fin (n + 1) => μZ n)).map
      (fun X : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))
  let G : ℕ → Measure ℝ := fun n =>
    (Measure.pi (fun _ : Fin (n + 1) => μG n)).map
      (fun X : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))
  have hcontZ : ∀ n, Measurable (fun X : Fin (n + 1) → Euc (l n) =>
      quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X)) := by
    intro n
    have hc : Continuous (fun X : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X)) := by
      unfold quadU matQuad sumNorm_v3
      fun_prop
    exact hc.measurable
  have hZchar : ∀ n, charFun (Z n) t =
      (realCosInt (Measure.pi (fun _ : Fin (n + 1) => μZ n))
        (fun x : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x)) t : ℂ) +
        Complex.I * (realSinInt (Measure.pi (fun _ : Fin (n + 1) => μZ n))
          (fun x : Fin (n + 1) → Euc (l n) =>
            quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x)) t : ℂ) := by
    intro n
    exact charFun_real_map_eq_integrals
      (μ := Measure.pi (fun _ : Fin (n + 1) => μZ n))
      (g := fun x : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x))
      (hcontZ n).aemeasurable t
  have hGchar : ∀ n, charFun (G n) t =
      (realCosInt (Measure.pi (fun _ : Fin (n + 1) => μG n))
        (fun x : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x)) t : ℂ) +
        Complex.I * (realSinInt (Measure.pi (fun _ : Fin (n + 1) => μG n))
          (fun x : Fin (n + 1) → Euc (l n) =>
            quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x)) t : ℂ) := by
    intro n
    have hc : Continuous (fun X : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X)) := by
      unfold quadU matQuad sumNorm_v3
      fun_prop
    exact charFun_real_map_eq_integrals
      (μ := Measure.pi (fun _ : Fin (n + 1) => μG n))
      (g := fun x : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x))
      hc.measurable.aemeasurable t
  have hcos : ∀ n,
      |(∫ x : Fin (n + 1) → Euc (l n),
          Real.cos (t * quadU (B n) (c n) (d n)
            (sumNorm_v3 n (empiricalScale n) x)) ∂
            (Measure.pi (fun _ : Fin (n + 1) => μZ n))) -
        (∫ x : Fin (n + 1) → Euc (l n),
          Real.cos (t * quadU (B n) (c n) (d n)
            (sumNorm_v3 n (empiricalScale n) x)) ∂
            (Measure.pi (fun _ : Fin (n + 1) => μG n)))| ≤
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t := by
    intro n
    exact cos_quadratic_replacement_bound n (empiricalScale n)
      (empiricalScale_nonneg n) (empiricalScale_sq n) (B n) (hB n) (c n) (d n)
      (hd n) (hCBnn n) (hCBop n) (h2Z n) (h2G n) (h4Z n) (h4G n) (h6Z n) (h6G n)
      (hmeanZ n) (hmeanG n) (hsecond n) (hM2nn n) (hM4nn n) (hM6nn n)
      (hM2Z n) (hM4Z n) (hM6Z n) (hM2G n) (hM4G n) (hM6G n) t
  have hsin : ∀ n,
      |(∫ x : Fin (n + 1) → Euc (l n),
          Real.sin (t * quadU (B n) (c n) (d n)
            (sumNorm_v3 n (empiricalScale n) x)) ∂
            (Measure.pi (fun _ : Fin (n + 1) => μZ n))) -
        (∫ x : Fin (n + 1) → Euc (l n),
          Real.sin (t * quadU (B n) (c n) (d n)
            (sumNorm_v3 n (empiricalScale n) x)) ∂
            (Measure.pi (fun _ : Fin (n + 1) => μG n)))| ≤
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t := by
    intro n
    exact sin_quadratic_replacement_bound n (empiricalScale n)
      (empiricalScale_nonneg n) (empiricalScale_sq n) (B n) (hB n) (c n) (d n)
      (hd n) (hCBnn n) (hCBop n) (h2Z n) (h2G n) (h4Z n) (h4G n) (h6Z n) (h6G n)
      (hmeanZ n) (hmeanG n) (hsecond n) (hM2nn n) (hM4nn n) (hM6nn n)
      (hM2Z n) (hM4Z n) (hM6Z n) (hM2G n) (hM4G n) (hM6G n) t
  have hdiff_norm : ∀ n, ‖charFun (Z n) t - charFun (G n) t‖ ≤
      2 * quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t := by
    intro n
    let CZ : ℝ := realCosInt (Measure.pi (fun _ : Fin (n + 1) => μZ n))
      (fun x : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x)) t
    let CG : ℝ := realCosInt (Measure.pi (fun _ : Fin (n + 1) => μG n))
      (fun x : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x)) t
    let SZ : ℝ := realSinInt (Measure.pi (fun _ : Fin (n + 1) => μZ n))
      (fun x : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x)) t
    let SG : ℝ := realSinInt (Measure.pi (fun _ : Fin (n + 1) => μG n))
      (fun x : Fin (n + 1) → Euc (l n) =>
        quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) x)) t
    have hZeq : charFun (Z n) t = (CZ : ℂ) + Complex.I * (SZ : ℂ) := by
      dsimp [CZ, SZ, realCosInt, realSinInt]
      exact hZchar n
    have hGeq : charFun (G n) t = (CG : ℂ) + Complex.I * (SG : ℂ) := by
      dsimp [CG, SG, realCosInt, realSinInt]
      exact hGchar n
    have hcosn : |CZ - CG| ≤
        quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t := by
      dsimp [CZ, CG, realCosInt]
      exact hcos n
    have hSinn : |SZ - SG| ≤
        quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t := by
      dsimp [SZ, SG, realSinInt]
      exact hsin n
    rw [hZeq, hGeq]
    have hsplit : ((CZ : ℂ) + Complex.I * (SZ : ℂ)) -
        ((CG : ℂ) + Complex.I * (SG : ℂ)) =
        ((CZ - CG : ℝ) : ℂ) + Complex.I * ((SZ - SG : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsplit]
    calc ‖((CZ - CG : ℝ) : ℂ) + Complex.I * ((SZ - SG : ℝ) : ℂ)‖
        ≤ ‖((CZ - CG : ℝ) : ℂ)‖ + ‖Complex.I * ((SZ - SG : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |CZ - CG| + |SZ - SG| := by
          have hnorm1 : ‖((CZ - CG : ℝ) : ℂ)‖ = |CZ - CG| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
          have hnorm2 : ‖Complex.I * ((SZ - SG : ℝ) : ℂ)‖ = |SZ - SG| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [hnorm1, hnorm2]
      _ ≤ quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t +
            quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t :=
          add_le_add hcosn hSinn
      _ = 2 * quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t := by
          ring
  have hnorm_tend : Tendsto (fun n : ℕ => ‖charFun (Z n) t - charFun (G n) t‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => hdiff_norm n) ?_
    simpa using hrep.const_mul (2 : ℝ)
  have hdiff_tend : Tendsto (fun n : ℕ => charFun (Z n) t - charFun (G n) t)
      atTop (𝓝 0) := by
    rwa [tendsto_zero_iff_norm_tendsto_zero]
  have hGauss' : Tendsto (fun n : ℕ => charFun (G n) t) atTop
      (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    simpa [G] using hGauss
  have hsum := hdiff_tend.add hGauss'
  simpa [Z, sub_add_cancel, add_zero] using hsum

/-- Empirical-to-Gaussian transfer for CDFs of normalised quadratic forms. -/
theorem product_quadratic_CDF_tendsto
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (c d : ℕ → ℝ) (hd : ∀ n : ℕ, 0 < d n)
    (CB : ℕ → ℝ) (hCBnn : ∀ n, 0 ≤ CB n)
    (hCBop : ∀ n, ∀ x : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) x‖ ≤ CB n * ‖x‖)
    (μZ μG : ∀ n : ℕ, Measure (Euc (l n)))
    [∀ n, IsProbabilityMeasure (μZ n)] [∀ n, IsProbabilityMeasure (μG n)]
    (h2Z : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μZ n))
    (h2G : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μG n))
    (h4Z : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μZ n))
    (h4G : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μG n))
    (h6Z : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μZ n))
    (h6G : ∀ n, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μG n))
    (hmeanZ : ∀ n, ∀ a : Fin (l n), ∫ z : Euc (l n), z a ∂(μZ n) = 0)
    (hmeanG : ∀ n, ∀ a : Fin (l n), ∫ z : Euc (l n), z a ∂(μG n) = 0)
    (hsecond : ∀ n (a b : Fin (l n)),
      ∫ z : Euc (l n), z a * z b ∂(μZ n) = ∫ z : Euc (l n), z a * z b ∂(μG n))
    (M2 M4 M6 : ℕ → ℝ)
    (hM2nn : ∀ n, 0 ≤ M2 n) (hM4nn : ∀ n, 0 ≤ M4 n) (hM6nn : ∀ n, 0 ≤ M6 n)
    (hM2Z : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) ≤ M2 n)
    (hM4Z : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) ≤ M4 n)
    (hM6Z : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) ≤ M6 n)
    (hM2G : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n)
    (hM4G : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n)
    (hM6G : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n)
    (hrep : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0))
    (hGauss : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))))
    (x : ℝ) :
    Tendsto (fun n : ℕ =>
      ((Measure.pi (fun _ : Fin (n + 1) => μZ n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))).real
        (Set.Iic x))
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  classical
  have hcharZ : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μZ n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
    intro t
    have hlim := charFun_quadU_product_tendsto l B hB c d hd CB hCBnn hCBop
      μZ μG h2Z h2G h4Z h4G h6Z h6G hmeanZ hmeanG hsecond
      M2 M4 M6 hM2nn hM4nn hM6nn hM2Z hM4Z hM6Z hM2G hM4G hM6G
      t (hrep t) (hGauss t)
    have hval : cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)) = charFun (gaussianReal 0 1) t := by
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rwa [hval] at hlim
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  exact RieszChaos.ProofsB.tendsto_real_Iic_of_tendsto_charFun hcharZ x

end
end RieszChaos.PathLossMixture
