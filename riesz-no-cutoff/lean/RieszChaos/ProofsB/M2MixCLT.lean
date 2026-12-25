module

public import RieszChaos.ProofsB.GaussianCLTTransfer
public import RieszChaos.ProofsB.GaussianCLTInstantiation
public import RieszChaos.ProofsB.M2MixLossAux
public import RieszChaos.ProofsB.M2WeightedProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Real Complex
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators
open scoped Matrix.Norms.L2Operator

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Wrapper around `product_quadratic_CDF_tendsto` allowing the strict
positivity of `d` and the moment bounds to hold only eventually.  Only the
finite initial segment is patched; the target sequence is unchanged
eventually. -/
lemma charFun_quadU_product_tendsto_eventual
    (l : ℕ → ℕ) (B : ∀ n : ℕ, Matrix (Fin (l n)) (Fin (l n)) ℝ)
    (hB : ∀ n : ℕ, (B n).IsHermitian)
    (c d : ℕ → ℝ)
    (hd : ∀ᶠ n : ℕ in atTop, 0 < d n)
    (CB : ℕ → ℝ) (hCBnn : ∀ n : ℕ, 0 ≤ CB n)
    (hCBop : ∀ n : ℕ, ∀ x : Euc (l n),
      ‖Matrix.toEuclideanCLM (n := Fin (l n)) (𝕜 := ℝ) (B n) x‖ ≤ CB n * ‖x‖)
    (μZ μG : ∀ n : ℕ, Measure (Euc (l n)))
    [∀ n : ℕ, IsProbabilityMeasure (μZ n)]
    [∀ n : ℕ, IsProbabilityMeasure (μG n)]
    (h2Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μZ n))
    (h4Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μZ n))
    (h6Z : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μZ n))
    (h2G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 2) (μG n))
    (h4G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 4) (μG n))
    (h6G : ∀ n : ℕ, Integrable (fun z : Euc (l n) => ‖z‖ ^ 6) (μG n))
    (hmeanZ : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μZ n) = 0)
    (hmeanG : ∀ n : ℕ, ∀ a : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a ∂(μG n) = 0)
    (hsecond : ∀ n : ℕ, ∀ a b : Fin (l n),
      ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μZ n) =
        ∫ z : Euc (l n), z.ofLp a * z.ofLp b ∂(μG n))
    (M2 M4 M6 : ℕ → ℝ)
    (hmom : ∀ᶠ n : ℕ in atTop,
      0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n)
    (hrep : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0))
    (hGauss : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))))
    : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μZ n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
  classical
  have hev : ∀ᶠ n : ℕ in atTop, 0 < d n ∧
      (0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) ≤ M6 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4 n ∧
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6 n) := hd.and hmom
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  let d' : ℕ → ℝ := fun n => if n < N0 then 1 else d n
  let M2' : ℕ → ℝ := fun n =>
    if n < N0 then (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) +
      (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) + 1 else M2 n
  let M4' : ℕ → ℝ := fun n =>
    if n < N0 then (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) +
      (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) + 1 else M4 n
  let M6' : ℕ → ℝ := fun n =>
    if n < N0 then (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) +
      (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) + 1 else M6 n
  have hd' : ∀ n : ℕ, 0 < d' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [d']; rw [ite_eq_left hn]; norm_num
    · dsimp [d']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).1
  have hintZ2 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 2
  have hintZ4 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 4
  have hintZ6 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 6
  have hintG2 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 2
  have hintG4 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 4
  have hintG6 : ∀ n, 0 ≤ ∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n) :=
    fun n => integral_nonneg fun z => pow_nonneg (norm_nonneg z) 6
  have hM2'nn : ∀ n, 0 ≤ M2' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M2']; rw [ite_eq_left hn]; linarith [hintZ2 n, hintG2 n]
    · dsimp [M2']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.1
  have hM4'nn : ∀ n, 0 ≤ M4' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M4']; rw [ite_eq_left hn]; linarith [hintZ4 n, hintG4 n]
    · dsimp [M4']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.1
  have hM6'nn : ∀ n, 0 ≤ M6' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M6']; rw [ite_eq_left hn]; linarith [hintZ6 n, hintG6 n]
    · dsimp [M6']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.1
  have hM2Z' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μZ n)) ≤ M2' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M2']; rw [ite_eq_left hn]; linarith [hintG2 n]
    · dsimp [M2']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.1
  have hM4Z' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μZ n)) ≤ M4' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M4']; rw [ite_eq_left hn]; linarith [hintG4 n]
    · dsimp [M4']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.1
  have hM6Z' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μZ n)) ≤ M6' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M6']; rw [ite_eq_left hn]; linarith [hintG6 n]
    · dsimp [M6']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.2.1
  have hM2G' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 2 ∂(μG n)) ≤ M2' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M2']; rw [ite_eq_left hn]; linarith [hintZ2 n]
    · dsimp [M2']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.2.2.1
  have hM4G' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 4 ∂(μG n)) ≤ M4' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M4']; rw [ite_eq_left hn]; linarith [hintZ4 n]
    · dsimp [M4']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.2.2.2.1
  have hM6G' : ∀ n, (∫ z : Euc (l n), ‖z‖ ^ 6 ∂(μG n)) ≤ M6' n := by
    intro n
    by_cases hn : n < N0
    · dsimp [M6']; rw [ite_eq_left hn]; linarith [hintZ6 n]
    · dsimp [M6']; rw [ite_eq_right hn]
      exact (hN0 n (le_of_not_gt hn)).2.2.2.2.2.2.2.2.2
  have heq_ev : ∀ᶠ n : ℕ in atTop,
      d' n = d n ∧ M2' n = M2 n ∧ M4' n = M4 n ∧ M6' n = M6 n := by
    refine Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩
    have hnot : ¬ n < N0 := not_lt.mpr hn
    dsimp [d', M2', M4', M6']
    simp [hnot]
  have hrep' : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d' n) (CB n) (M2' n) (M4' n) (M6' n) t)
      atTop (𝓝 0) := by
    intro t
    refine (hrep t).congr' ?_
    filter_upwards [heq_ev] with n hn
    rcases hn with ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]
  have hGauss' : ∀ t : ℝ, Tendsto (fun n : ℕ =>
      charFun ((Measure.pi (fun _ : Fin (n + 1) => μG n)).map
        (fun X : Fin (n + 1) → Euc (l n) =>
          quadU (B n) (c n) (d' n) (sumNorm_v3 n (empiricalScale n) X))) t)
      atTop (𝓝 (cexp (-((t : ℂ) ^ 2) * (1 / 2 : ℂ)))) := by
    intro t
    refine (hGauss t).congr' ?_
    filter_upwards [heq_ev] with n hn
    rcases hn with ⟨h1, _, _, _⟩
    simp only [h1]
  intro t
  have hchar := charFun_quadU_product_tendsto l B hB c d' hd' CB hCBnn hCBop
    μZ μG h2Z h2G h4Z h4G h6Z h6G hmeanZ hmeanG hsecond
    M2' M4' M6' hM2'nn hM4'nn hM6'nn
    hM2Z' hM4Z' hM6Z' hM2G' hM4G' hM6G' t (hrep' t) (hGauss' t)
  refine hchar.congr' ?_
  filter_upwards [heq_ev] with n hn
  rcases hn with ⟨h1, _, _, _⟩
  simp only [h1]



open RieszChaos.ProofsB.Mixture

/-- Exact second moment of the Gaussian one-particle `X` law: its covariance
is the identity, so `∫ ‖z‖² = l`. -/
lemma gaussPLXLaw_norm_sq_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) A) :
    (∫ z : Euc l, ‖z‖ ^ 2 ∂(gaussPLXLaw f φ)) = (l : ℝ) := by
  classical
  have h2raw := gaussPLXLaw_norm_pow_le (f := f) φ hφ hA0 hCb 1
  have hnorm_int : Integrable (fun z : Euc l => ‖z‖ ^ 2) (gaussPLXLaw f φ) := by
    simpa using h2raw.1
  have hcoord_int : ∀ a : Fin l,
      Integrable (fun z : Euc l => (z.ofLp a) ^ 2) (gaussPLXLaw f φ) := by
    intro a
    have hmeas : AEStronglyMeasurable (fun z : Euc l => (z.ofLp a) ^ 2)
        (gaussPLXLaw f φ) := by
      have hcont : Continuous (fun z : Euc l => (z.ofLp a) ^ 2) := by fun_prop
      exact hcont.aestronglyMeasurable
    refine Integrable.mono' hnorm_int hmeas ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : |z.ofLp a| ≤ ‖z‖ := by
      simpa using PiLp.norm_apply_le (x := z) a
    have hsq := pow_le_pow_left₀ (abs_nonneg (z.ofLp a)) hle 2
    simpa [sq_abs] using hsq
  have hfun : (fun z : Euc l => ‖z‖ ^ 2) =
      fun z => ∑ a : Fin l, (z.ofLp a) ^ 2 := by
    funext z
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hfun, integral_finsetSum Finset.univ (fun a _ => hcoord_int a)]
  have hcoord : ∀ a : Fin l,
      (∫ z : Euc l, (z.ofLp a) ^ 2 ∂(gaussPLXLaw f φ)) = 1 := by
    intro a
    have hcov := gaussPLXLaw_cov_eq_stdGaussian (f := f) φ hφ horth a a
    have hstd := stdGaussian_coord_second (l := l) a a
    have h1 : (∫ z : Euc l, z.ofLp a * z.ofLp a ∂(gaussPLXLaw f φ)) = 1 := by
      rw [hcov]
      simpa using hstd
    simpa [pow_two] using h1
  simp [hcoord]

/-- Lipschitz bound for `cos (t * quadU B c d ·)` in the norm-weighted form
used by the weighted replacement lemma. -/
lemma cos_quadU_lipschitz {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (c d t : ℝ) (hd : 0 < d) :
    (0 ≤ |t| * ‖B‖ / d) ∧
    ∀ x y : Euc l,
      |Real.cos (t * quadU B c d x) - Real.cos (t * quadU B c d y)| ≤
        (|t| * ‖B‖ / d) * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hdn : 0 ≤ d := hd.le
  refine ⟨by positivity, fun x y => ?_⟩
  have hcos := Real.abs_cos_sub_cos_le (t * quadU B c d x) (t * quadU B c d y)
  have hq : quadU B c d x - quadU B c d y = (matQuad B x - matQuad B y) / d := by
    unfold quadU; ring
  have hstep1 : |Real.cos (t * quadU B c d x) - Real.cos (t * quadU B c d y)| ≤
      |t| * |matQuad B x - matQuad B y| / d := by
    calc |Real.cos (t * quadU B c d x) - Real.cos (t * quadU B c d y)|
        ≤ |t * quadU B c d x - t * quadU B c d y| := hcos
      _ = |t| * |quadU B c d x - quadU B c d y| := by
          rw [← mul_sub, abs_mul]
      _ = |t| * (|matQuad B x - matQuad B y| / d) := by
          rw [hq, abs_div, abs_of_pos hd]
      _ = |t| * |matQuad B x - matQuad B y| / d := by ring
  have hmat := ProofsB.Mixture.abs_matQuad_sub_le B x y
  have hBnn : 0 ≤ ‖B‖ := norm_nonneg _
  have habs0 : 0 ≤ |t| := abs_nonneg _
  have hstep2 : |t| * |matQuad B x - matQuad B y| / d ≤
      |t| * (‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖)) / d := by
    gcongr
  calc |Real.cos (t * quadU B c d x) - Real.cos (t * quadU B c d y)|
      ≤ |t| * (‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖)) / d := hstep1.trans hstep2
    _ = (|t| * ‖B‖ / d) * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring

/-- Lipschitz bound for `sin (t * quadU B c d ·)` in the norm-weighted form
used by the weighted replacement lemma. -/
lemma sin_quadU_lipschitz {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (c d t : ℝ) (hd : 0 < d) :
    (0 ≤ |t| * ‖B‖ / d) ∧
    ∀ x y : Euc l,
      |Real.sin (t * quadU B c d x) - Real.sin (t * quadU B c d y)| ≤
        (|t| * ‖B‖ / d) * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hdn : 0 ≤ d := hd.le
  refine ⟨by positivity, fun x y => ?_⟩
  have hsin := Real.abs_sin_sub_sin_le (t * quadU B c d x) (t * quadU B c d y)
  have hq : quadU B c d x - quadU B c d y = (matQuad B x - matQuad B y) / d := by
    unfold quadU; ring
  have hstep1 : |Real.sin (t * quadU B c d x) - Real.sin (t * quadU B c d y)| ≤
      |t| * |matQuad B x - matQuad B y| / d := by
    calc |Real.sin (t * quadU B c d x) - Real.sin (t * quadU B c d y)|
        ≤ |t * quadU B c d x - t * quadU B c d y| := hsin
      _ = |t| * |quadU B c d x - quadU B c d y| := by
          rw [← mul_sub, abs_mul]
      _ = |t| * (|matQuad B x - matQuad B y| / d) := by
          rw [hq, abs_div, abs_of_pos hd]
      _ = |t| * |matQuad B x - matQuad B y| / d := by ring
  have hmat := ProofsB.Mixture.abs_matQuad_sub_le B x y
  have hstep2 : |t| * |matQuad B x - matQuad B y| / d ≤
      |t| * (‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖)) / d := by
    gcongr
  calc |Real.sin (t * quadU B c d x) - Real.sin (t * quadU B c d y)|
      ≤ |t| * (‖B‖ * ‖x - y‖ * (‖x‖ + ‖y‖)) / d := hstep1.trans hstep2
    _ = (|t| * ‖B‖ / d) * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring

end

end RieszChaos.PathLossMixture
