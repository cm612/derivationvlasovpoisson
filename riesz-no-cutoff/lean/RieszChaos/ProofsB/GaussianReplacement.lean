module

public import RieszChaos.ProofsB.GaussianMajorant
public import RieszChaos.ProofsB.GaussianEmpiricalMoments

/-!
# Quadratic Taylor replacement for the Gaussian loss bound

Integrals of the first and second Taylor coefficients `quadEll` and `quadQ`
agree for two probability measures on `Euc l` with the same zero mean and
coordinate covariance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

section PolyIntegrals

variable {l : ℕ}

lemma abs_coord_le_norm (z : Euc l) (a : Fin l) : |z.ofLp a| ≤ ‖z‖ := by
  have h := PiLp.norm_apply_le (p := 2) z a
  simpa [Real.norm_eq_abs] using h

lemma integrable_coord_mul {μ : Measure (Euc l)}
    [IsFiniteMeasure μ] (a b : Fin l)
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) :
    Integrable (fun z : Euc l => z.ofLp a * z.ofLp b) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Euc l => z.ofLp a * z.ofLp b) μ := by
    have hc : Continuous (fun z : Euc l => z.ofLp a * z.ofLp b) := by fun_prop
    exact hc.aestronglyMeasurable
  refine Integrable.mono' h2 hmeas ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  calc |z.ofLp a| * |z.ofLp b|
      ≤ ‖z‖ * ‖z‖ := mul_le_mul (abs_coord_le_norm z a) (abs_coord_le_norm z b)
        (abs_nonneg _) (norm_nonneg _)
    _ = ‖z‖ ^ 2 := by ring

lemma integrable_inner_mul {μ : Measure (Euc l)}
    [IsFiniteMeasure μ] (u : Euc l)
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) :
    Integrable (fun z : Euc l => (⟪u, z⟫_ℝ) ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Euc l => (⟪u, z⟫_ℝ) ^ 2) μ := by
    have hc : Continuous (fun z : Euc l => (⟪u, z⟫_ℝ) ^ 2) := by fun_prop
    exact hc.aestronglyMeasurable
  refine Integrable.mono' (h2.const_mul (‖u‖ ^ 2)) hmeas ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (abs_nonneg (⟪u, z⟫_ℝ)) (abs_real_inner_le_norm u z) 2
  simpa [sq_abs, mul_pow] using h

lemma matQuad_eq_sum_coord (B : Matrix (Fin l) (Fin l) ℝ) (z : Euc l) :
    matQuad B z = ∑ a : Fin l, ∑ b : Fin l, B a b * (z.ofLp a * z.ofLp b) := by
  rw [matQuad_eq_dot]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma integrable_matQuad {μ : Measure (Euc l)}
    [IsFiniteMeasure μ] (B : Matrix (Fin l) (Fin l) ℝ)
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) :
    Integrable (fun z : Euc l => matQuad B z) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Euc l => matQuad B z) μ := by
    have hc : Continuous (fun z : Euc l => matQuad B z) := by
      unfold matQuad; fun_prop
    exact hc.aestronglyMeasurable
  let CB : ℝ := ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B‖
  refine Integrable.mono' (h2.const_mul CB) hmeas ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  calc |matQuad B z|
      = |⟪z, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B z⟫_ℝ| := rfl
    _ ≤ ‖z‖ * ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B z‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * (CB * ‖z‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B).le_opNorm z
    _ = CB * ‖z‖ ^ 2 := by ring

lemma inner_eq_sum_coord (u z : Euc l) :
    ⟪u, z⟫_ℝ = ∑ a : Fin l, z.ofLp a * u.ofLp a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_comm]

lemma integrable_finset_sum_fn {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  revert hf
  refine Finset.induction_on s ?base ?step
  · intro _
    simpa using integrable_zero (E := ℝ) (μ := μ)
  · intro a s ha ih hf
    have hsplit : (fun x => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hsplit]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_sum_mul_coord {l : ℕ} {μ : Measure (Euc l)}
    [IsFiniteMeasure μ] (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (u : Euc l) :
    (∫ z : Euc l, ∑ a : Fin l, ∑ b : Fin l,
        (u.ofLp a * u.ofLp b) * (z.ofLp a * z.ofLp b) ∂μ) =
      ∑ a : Fin l, ∑ b : Fin l,
        (u.ofLp a * u.ofLp b) * ∫ z : Euc l, z.ofLp a * z.ofLp b ∂μ := by
  have hinner_int : ∀ a : Fin l,
      Integrable (fun z : Euc l => ∑ b : Fin l,
        (u.ofLp a * u.ofLp b) * (z.ofLp a * z.ofLp b)) μ := by
    intro a
    refine integrable_finset_sum_fn Finset.univ _ fun b _ => ?_
    exact (integrable_coord_mul a b h2).const_mul _
  rw [integral_finsetSum _ (fun a _ => hinner_int a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm_int : ∀ b ∈ (Finset.univ : Finset (Fin l)),
      Integrable (fun z : Euc l =>
        (u.ofLp a * u.ofLp b) * (z.ofLp a * z.ofLp b)) μ := by
    intro b _
    exact (integrable_coord_mul a b h2).const_mul _
  rw [integral_finsetSum _ hterm_int]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact integral_const_mul _ _

lemma integral_matQuad_eq_of_coord_second {μ ν : Measure (Euc l)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : Matrix (Fin l) (Fin l) ℝ)
    (hCov : ∀ a b : Fin l,
      ∫ z : Euc l, z.ofLp a * z.ofLp b ∂μ =
        ∫ z : Euc l, z.ofLp a * z.ofLp b ∂ν)
    (h2μ : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (h2ν : Integrable (fun z : Euc l => ‖z‖ ^ 2) ν) :
    ∫ z : Euc l, matQuad B z ∂μ = ∫ z : Euc l, matQuad B z ∂ν := by
  have hpoly : ∀ z : Euc l, matQuad B z =
      ∑ a : Fin l, ∑ b : Fin l, B a b * (z.ofLp a * z.ofLp b) :=
    matQuad_eq_sum_coord B
  have hint : ∀ (m : Measure (Euc l)) [IsFiniteMeasure m],
      Integrable (fun z : Euc l => ‖z‖ ^ 2) m →
      Integrable (fun z : Euc l => matQuad B z) m :=
    fun m _ h2 => integrable_matQuad B h2
  have hcalc : ∀ (m : Measure (Euc l)) [IsFiniteMeasure m]
      (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) m),
      ∫ z : Euc l, matQuad B z ∂m =
        ∑ a : Fin l, ∑ b : Fin l,
          B a b * ∫ z : Euc l, z.ofLp a * z.ofLp b ∂m := by
    intro m hm h2
    simp_rw [hpoly]
    have hinner_int : ∀ a : Fin l,
        Integrable (fun z : Euc l => ∑ b : Fin l,
          B a b * (z.ofLp a * z.ofLp b)) m := by
      intro a
      refine integrable_finset_sum_fn Finset.univ _ fun b _ => ?_
      exact (integrable_coord_mul a b h2).const_mul _
    rw [integral_finsetSum _ (fun a _ => hinner_int a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hterm_int : ∀ b ∈ (Finset.univ : Finset (Fin l)),
        Integrable (fun z : Euc l => B a b * (z.ofLp a * z.ofLp b)) m := by
      intro b _
      exact (integrable_coord_mul a b h2).const_mul _
    rw [integral_finsetSum _ hterm_int]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact integral_const_mul _ _
  rw [hcalc μ h2μ, hcalc ν h2ν]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hCov a b]

/-- Equality of `∫ ⟪u,z⟫²` for two measures with the same coordinate second
moments. -/
lemma integral_inner_sq_eq_of_coord_second {μ ν : Measure (Euc l)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hCov : ∀ a b : Fin l,
      ∫ z : Euc l, z.ofLp a * z.ofLp b ∂μ =
        ∫ z : Euc l, z.ofLp a * z.ofLp b ∂ν)
    (h2μ : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (h2ν : Integrable (fun z : Euc l => ‖z‖ ^ 2) ν)
    (u : Euc l) :
    ∫ z : Euc l, (⟪u, z⟫_ℝ) ^ 2 ∂μ = ∫ z : Euc l, (⟪u, z⟫_ℝ) ^ 2 ∂ν := by
  have hpoly : ∀ z : Euc l, (⟪u, z⟫_ℝ) ^ 2 =
      ∑ a : Fin l, ∑ b : Fin l,
        (u.ofLp a * u.ofLp b) * (z.ofLp a * z.ofLp b) := by
    intro z
    rw [inner_eq_sum_coord]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hpoly]
  rw [integral_sum_sum_mul_coord h2μ u, integral_sum_sum_mul_coord h2ν u]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hCov a b]

lemma integrable_inner_linear {μ : Measure (Euc l)} [IsProbabilityMeasure μ] (u : Euc l)
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) :
    Integrable (fun z : Euc l => ⟪u, z⟫_ℝ) μ := by
  have hintId : Integrable (fun z : Euc l => z) μ :=
    integrable_of_norm2 h2 continuous_id.aestronglyMeasurable
  have h : Integrable (fun z : Euc l => ⟪z, u⟫_ℝ) μ := hintId.inner_const u
  exact h.congr (ae_of_all _ fun z => (real_inner_comm z u).symm)

lemma integral_inner_linear_eq_zero {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (u : Euc l) (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (hmean : ∫ z : Euc l, z ∂μ = 0) :
    ∫ z : Euc l, ⟪u, z⟫_ℝ ∂μ = 0 := by
  have hintId : Integrable (fun z : Euc l => z) μ :=
    integrable_of_norm2 h2 continuous_id.aestronglyMeasurable
  have h := integral_inner (μ := μ) (𝕜 := ℝ) hintId u
  rw [hmean] at h
  simpa using h

lemma integral_quadEll_eq_zero {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ) (A : Euc l)
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (hmean : ∫ z : Euc l, z ∂μ = 0) :
    ∫ z : Euc l, quadEll B ψ c δ A z ∂μ = 0 := by
  have hfun : (fun z : Euc l => quadEll B ψ c δ A z) =
      fun z => (iteratedDeriv 1 ψ (quadU B c δ A) * (2 / δ)) *
        ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫_ℝ := by
    funext z
    unfold quadEll
    ring
  rw [hfun, integral_const_mul,
    integral_inner_linear_eq_zero _ h2 hmean, mul_zero]

lemma quadEll_eq_scalar_inner (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ)
    (A z : Euc l) :
    quadEll B ψ c δ A z =
      (iteratedDeriv 1 ψ (quadU B c δ A) * (2 / δ)) *
        ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫_ℝ := by
  unfold quadEll
  ring

lemma quadQ_eq_scalar_forms (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ)
    (A z : Euc l) :
    quadQ B ψ c δ A z =
      (2 * iteratedDeriv 2 ψ (quadU B c δ A) / δ ^ 2) *
          (⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫_ℝ) ^ 2 +
        (iteratedDeriv 1 ψ (quadU B c δ A) / δ) * matQuad B z := by
  unfold quadQ
  ring

lemma integral_quadQ_eq_of_coord_second {μ ν : Measure (Euc l)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ) (A : Euc l)
    (hCov : ∀ a b : Fin l,
      ∫ z : Euc l, z.ofLp a * z.ofLp b ∂μ =
        ∫ z : Euc l, z.ofLp a * z.ofLp b ∂ν)
    (h2μ : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ)
    (h2ν : Integrable (fun z : Euc l => ‖z‖ ^ 2) ν) :
    ∫ z : Euc l, quadQ B ψ c δ A z ∂μ =
      ∫ z : Euc l, quadQ B ψ c δ A z ∂ν := by
  let c1 : ℝ := 2 * iteratedDeriv 2 ψ (quadU B c δ A) / δ ^ 2
  let c2 : ℝ := iteratedDeriv 1 ψ (quadU B c δ A) / δ
  let u : Euc l := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A
  have hcalc : ∀ (m : Measure (Euc l)) [IsFiniteMeasure m]
      (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) m),
      ∫ z : Euc l, quadQ B ψ c δ A z ∂m =
        c1 * ∫ z : Euc l, (⟪u, z⟫_ℝ) ^ 2 ∂m +
          c2 * ∫ z : Euc l, matQuad B z ∂m := by
    intro m hm h2
    have hfun : (fun z : Euc l => quadQ B ψ c δ A z) =
        fun z => c1 * (⟪u, z⟫_ℝ) ^ 2 + c2 * matQuad B z := by
      funext z
      exact quadQ_eq_scalar_forms B ψ c δ A z
    rw [hfun]
    have hi1 : Integrable (fun z : Euc l => c1 * (⟪u, z⟫_ℝ) ^ 2) m :=
      (integrable_inner_mul u h2).const_mul c1
    have hi2 : Integrable (fun z : Euc l => c2 * matQuad B z) m :=
      (integrable_matQuad B h2).const_mul c2
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  rw [hcalc μ h2μ, hcalc ν h2ν]
  rw [integral_inner_sq_eq_of_coord_second hCov h2μ h2ν u,
    integral_matQuad_eq_of_coord_second B hCov h2μ h2ν]

lemma integrable_quadEll {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ) (A : Euc l)
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) :
    Integrable (fun z : Euc l => quadEll B ψ c δ A z) μ := by
  have hfun : (fun z : Euc l => quadEll B ψ c δ A z) =
      fun z => (iteratedDeriv 1 ψ (quadU B c δ A) * (2 / δ)) *
        ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫_ℝ := by
    funext z; exact quadEll_eq_scalar_inner B ψ c δ A z
  rw [hfun]
  exact (integrable_inner_linear _ h2).const_mul _

lemma integrable_quadQ {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ) (A : Euc l)
    (h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ) :
    Integrable (fun z : Euc l => quadQ B ψ c δ A z) μ := by
  let c1 : ℝ := 2 * iteratedDeriv 2 ψ (quadU B c δ A) / δ ^ 2
  let c2 : ℝ := iteratedDeriv 1 ψ (quadU B c δ A) / δ
  let u : Euc l := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A
  have hfun : (fun z : Euc l => quadQ B ψ c δ A z) =
      fun z => c1 * (⟪u, z⟫_ℝ) ^ 2 + c2 * matQuad B z := by
    funext z; exact quadQ_eq_scalar_forms B ψ c δ A z
  rw [hfun]
  exact ((integrable_inner_mul u h2).const_mul c1).add
    ((integrable_matQuad B h2).const_mul c2)


section GaussianTails

variable {l : ℕ}

/-- Upper Gaussian tail at deviation `S/4`, with an eigenvalue bound. -/
lemma stdGaussian_euclidQuad_upper_tail_of_eigen_bound
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (MB : ℝ) (hMB1 : 1 ≤ MB)
    (hMB : ∀ i : Fin l, |hB.eigenvalues i| ≤ MB)
    {S : ℝ} (hSdef : S = ∑ a : Fin l, ∑ b : Fin l, (B a b) ^ 2)
    (hS1 : 1 ≤ S) :
    (stdGaussian (Euc l)).real
        {y : Euc l | S / 4 ≤ ProofsB.euclidQuad B y} ≤
      Real.exp (-(S / (128 * MB))) := by
  classical
  let b : ℝ := 1 / (16 * MB)
  have hMBpos : 0 < MB := lt_of_lt_of_le zero_lt_one hMB1
  have hb0 : 0 ≤ b := by positivity
  have hb : ∀ i : Fin l, |b * hB.eigenvalues i| ≤ 1 / 4 := by
    intro i
    rw [abs_mul, abs_of_nonneg hb0]
    have h1 := hMB i
    calc b * |hB.eigenvalues i| ≤ b * MB := by gcongr
      _ = 1 / 16 := by simp [b]; field_simp [hMBpos.ne']
      _ ≤ 1 / 4 := by norm_num
  have htail := ProofsB.stdGaussian_euclidQuad_upper_tail B hB hb0 hb
    (δ := S / 4)
  have hsum : ∑ i : Fin l, (hB.eigenvalues i) ^ 2 = S := by
    rw [hSdef]
    exact sum_eigen_sq_eq_frobenius B hB
  rw [hsum] at htail
  refine htail.trans ?_
  apply Real.exp_le_exp.mpr
  have hSpos : 0 ≤ S := le_trans zero_le_one hS1
  have hcoef : (1 : ℝ) / (128 * MB) ≤ b / 4 - 2 * b ^ 2 := by
    have hb4 : b / 4 = 1 / (64 * MB) := by
      simp only [b]
      field_simp
      ring
    have hb2 : 2 * b ^ 2 = 1 / (128 * MB ^ 2) := by
      simp only [b]
      field_simp
      ring
    rw [hb4, hb2]
    have hsq : 1 / (128 * MB ^ 2) ≤ 1 / (128 * MB) := by
      apply one_div_le_one_div_of_le (by positivity) ?_
      have hMB2 : MB ≤ MB ^ 2 := by nlinarith
      linarith
    have hsplit : 1 / (64 * MB) = 1 / (128 * MB) + 1 / (128 * MB) := by
      field_simp
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcoef hSpos
  calc -(b * (S / 4)) + 2 * b ^ 2 * S
      = -(S * (b / 4 - 2 * b ^ 2)) := by ring
    _ ≤ -(S * (1 / (128 * MB))) := by linarith
    _ = -(S / (128 * MB)) := by ring

/-- Lower Gaussian tail at deviation `S/4` under the spectral covariance-`1+B`
law, with an eigenvalue bound. -/
lemma eigenGaussianLaw_euclidQuad_lower_tail_of_eigen_bound
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i)
    (MB : ℝ) (hMB1 : 1 ≤ MB)
    (hMB : ∀ i : Fin l, |hB.eigenvalues i| ≤ MB)
    {S : ℝ} (hSdef : S = ∑ a : Fin l, ∑ b : Fin l, (B a b) ^ 2)
    (hS1 : 1 ≤ S) :
    (ProofsB.eigenGaussianLaw B hB).real
        {y : Euc l | ProofsB.euclidQuad B y - S ≤ -(S / 4)} ≤
      Real.exp (-(S / (1024 * MB ^ 2))) := by
  classical
  let b : ℝ := 1 / (128 * MB ^ 2)
  have hMBpos : 0 < MB := lt_of_lt_of_le zero_lt_one hMB1
  have hb0 : 0 ≤ b := by positivity
  have hb : ∀ i : Fin l,
      |b * (hB.eigenvalues i * (1 + hB.eigenvalues i))| ≤ 1 / 4 := by
    intro i
    have h1 := hMB i
    have h2 := hpos i
    have hle1 : 1 + hB.eigenvalues i ≤ 2 * MB := by
      have : hB.eigenvalues i ≤ MB := (abs_le.mp h1).2
      linarith
    have hnonneg : 0 ≤ 1 + hB.eigenvalues i := h2
    have hprod : |hB.eigenvalues i * (1 + hB.eigenvalues i)| ≤ 2 * MB ^ 2 := by
      rw [abs_mul, abs_of_nonneg hnonneg]
      calc |hB.eigenvalues i| * (1 + hB.eigenvalues i)
          ≤ MB * (2 * MB) :=
            mul_le_mul h1 hle1 hnonneg (le_trans (abs_nonneg _) h1)
        _ = 2 * MB ^ 2 := by ring
    rw [abs_mul, abs_of_nonneg hb0]
    calc b * |hB.eigenvalues i * (1 + hB.eigenvalues i)|
        ≤ b * (2 * MB ^ 2) := by gcongr
      _ = 1 / 64 := by
          simp only [b]
          field_simp
          ring
      _ ≤ 1 / 4 := by norm_num
  have htail := ProofsB.eigenGaussianLaw_euclidQuad_lower_tail B hB hpos hb0 hb
    (δ := S / 4)
  have hsum : ∑ i : Fin l, (hB.eigenvalues i) ^ 2 = S := by
    rw [hSdef]
    exact sum_eigen_sq_eq_frobenius B hB
  have hsum2 : ∑ i : Fin l,
      (hB.eigenvalues i * (1 + hB.eigenvalues i)) ^ 2 ≤ 4 * MB ^ 2 * S := by
    have hterm : ∀ i : Fin l,
        (hB.eigenvalues i * (1 + hB.eigenvalues i)) ^ 2 ≤
          4 * MB ^ 2 * (hB.eigenvalues i) ^ 2 := by
      intro i
      have h1 := hMB i
      have h2 := hpos i
      have hle1 : 1 + hB.eigenvalues i ≤ 2 * MB := by
        have : hB.eigenvalues i ≤ MB := (abs_le.mp h1).2
        linarith
      have hnn : 0 ≤ 1 + hB.eigenvalues i := h2
      have hsq : (1 + hB.eigenvalues i) ^ 2 ≤ (2 * MB) ^ 2 := by
        exact pow_le_pow_left₀ hnn hle1 2
      calc (hB.eigenvalues i * (1 + hB.eigenvalues i)) ^ 2
          = (hB.eigenvalues i) ^ 2 * (1 + hB.eigenvalues i) ^ 2 := by ring
        _ ≤ (hB.eigenvalues i) ^ 2 * (2 * MB) ^ 2 := by gcongr
        _ = 4 * MB ^ 2 * (hB.eigenvalues i) ^ 2 := by ring
    calc ∑ i : Fin l, (hB.eigenvalues i * (1 + hB.eigenvalues i)) ^ 2
        ≤ ∑ i : Fin l, 4 * MB ^ 2 * (hB.eigenvalues i) ^ 2 :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * MB ^ 2 * ∑ i : Fin l, (hB.eigenvalues i) ^ 2 := by
          rw [Finset.mul_sum]
      _ = 4 * MB ^ 2 * S := by rw [hsum]
  have hevent : {y : Euc l | ProofsB.euclidQuad B y - S ≤ -(S / 4)} =
      {y : Euc l | ProofsB.euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2
        ≤ -(S / 4)} := by
    rw [hsum]
  rw [hevent]
  refine htail.trans ?_
  apply Real.exp_le_exp.mpr
  have hSpos : 0 ≤ S := le_trans zero_le_one hS1
  have hcoef : (1 : ℝ) / (1024 * MB ^ 2) ≤ b / 4 - 8 * b ^ 2 * MB ^ 2 := by
    have hb4 : b / 4 = 1 / (512 * MB ^ 2) := by
      simp only [b]; field_simp; ring
    have hb2 : 8 * b ^ 2 * MB ^ 2 = 1 / (2048 * MB ^ 2) := by
      simp only [b]; field_simp; ring
    rw [hb4, hb2]
    have hdiff : 1 / (512 * MB ^ 2) - 1 / (2048 * MB ^ 2) =
        3 / (2048 * MB ^ 2) := by field_simp; ring
    have hle : 1 / (1024 * MB ^ 2) ≤ 3 / (2048 * MB ^ 2) := by
      have : (1 : ℝ) / (1024 * MB ^ 2) ≤ 1 / (1024 * MB ^ 2) + 1 / (2048 * MB ^ 2) := by
        have hpos2 : 0 < 1 / (2048 * MB ^ 2) := by positivity
        linarith
      have hsum' : 1 / (1024 * MB ^ 2) + 1 / (2048 * MB ^ 2) =
          3 / (2048 * MB ^ 2) := by field_simp; ring
      linarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcoef hSpos
  have htarget : -(b * (S / 4)) + 2 * b ^ 2 * (4 * MB ^ 2 * S) ≤
      -(S / (1024 * MB ^ 2)) := by
    calc -(b * (S / 4)) + 2 * b ^ 2 * (4 * MB ^ 2 * S)
        = -(S * (b / 4 - 8 * b ^ 2 * MB ^ 2)) := by ring
      _ ≤ -(S * (1 / (1024 * MB ^ 2))) := by linarith
      _ = -(S / (1024 * MB ^ 2)) := by ring
  have hle := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ 2 * b ^ 2)
  linarith


end GaussianTails


end PolyIntegrals

end

end RieszChaos
