module

public import RieszChaos.ProofsB.GaussianQuadraticTail
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian quadratic tails for a Hermitian matrix under `stdGaussian`

Extends `GaussianQuadraticTail` from diagonal sums to a general Hermitian
matrix `B` under the standard Gaussian vector on `EuclideanSpace ℝ (Fin l)`:
the spectral theorem `Matrix.IsHermitian.eigenvectorBasis` turns
`⟪y, B y⟫ - tr B` into the diagonal chaos `∑ λ_i (ξ_i² - 1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- The centred Gaussian quadratic form `xᵀ B x - tr B` on Euclidean space. -/
noncomputable def euclidQuad {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (y : EuclideanSpace ℝ (Fin l)) : ℝ :=
  ⟪y, (Matrix.toEuclideanLin B) y⟫_ℝ - B.trace

lemma measurable_euclidQuad {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) :
    Measurable (euclidQuad B) := by
  unfold euclidQuad
  fun_prop

/-- Spectral expansion: in the eigenbasis of a Hermitian `B`, the shifted
quadratic form is the diagonal sum `∑ λ_i (x_i² - 1)`. -/
lemma euclidQuad_eigenbasis_sum {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (hB : B.IsHermitian) (x : Fin l → ℝ) :
    euclidQuad B (∑ i, x i • hB.eigenvectorBasis i) =
      ∑ i, hB.eigenvalues i * (x i ^ 2 - 1) := by
  set b := hB.eigenvectorBasis with hbdef
  let T : EuclideanSpace ℝ (Fin l) := ∑ i, x i • b i
  have hT : T = ∑ i, x i • b i := rfl
  have hbapp : ∀ i, (Matrix.toEuclideanLin B) (b i) = hB.eigenvalues i • b i := by
    intro i
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toLpLin]
    simpa using hB.mulVec_eigenvectorBasis i
  have hinner : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then (1 : ℝ) else 0 :=
    fun i j => OrthonormalBasis.inner_eq_ite b i j
  have hexp : ⟪T, (Matrix.toEuclideanLin B) T⟫_ℝ =
      ∑ i, hB.eigenvalues i * (x i) ^ 2 := by
    calc ⟪T, (Matrix.toEuclideanLin B) T⟫_ℝ
        = ⟪T, ∑ i, x i • ((Matrix.toEuclideanLin B) (b i))⟫_ℝ := by
            congr 1
            rw [hT, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul]
      _ = ⟪T, ∑ i, x i • (hB.eigenvalues i • b i)⟫_ℝ := by simp_rw [hbapp]
      _ = ∑ i, ∑ j, x i * (x j * (hB.eigenvalues j * ⟪b i, b j⟫_ℝ)) := by
            rw [hT]
            simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
            simp only [starRingEnd_apply, star_trivial]
      _ = ∑ i, hB.eigenvalues i * (x i) ^ 2 := by
            simp_rw [hinner]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [ite_eq_left rfl]
              simp [sq]
              ring
            · intro j _ hji
              rw [ite_eq_right (Ne.symm hji)]
              ring
            · intro hi
              simp at hi
  have htrace : B.trace = ∑ i, hB.eigenvalues i := by
    simpa using hB.trace_eq_sum_eigenvalues
  unfold euclidQuad
  rw [hexp, htrace]
  rw [show (∑ i, hB.eigenvalues i * (x i ^ 2 - 1)) =
      (∑ i, hB.eigenvalues i * x i ^ 2) - ∑ i, hB.eigenvalues i by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one]]

/-- Upper tail of `⟪y, B y⟫ - tr B` for `y ~ stdGaussian` and Hermitian `B`. -/
theorem stdGaussian_euclidQuad_upper_tail {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    {b δ : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ i : Fin l, |b * hB.eigenvalues i| ≤ 1 / 4) :
    (stdGaussian (EuclideanSpace ℝ (Fin l))).real
        {y : EuclideanSpace ℝ (Fin l) | δ ≤ euclidQuad B y} ≤
      Real.exp (-(b * δ) + 2 * b ^ 2 * ∑ i : Fin l, (hB.eigenvalues i) ^ 2) := by
  let T : (Fin l → ℝ) → EuclideanSpace ℝ (Fin l) :=
    fun x => ∑ i, x i • hB.eigenvectorBasis i
  have hTmeas : Measurable T := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_pi_apply i).smul_const (hB.eigenvectorBasis i)
  have hmap : stdGaussian (EuclideanSpace ℝ (Fin l)) =
      (stdNormalPi l).map T := by
    simpa [stdNormalPi, T] using (stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis)
  have hset : MeasurableSet
      {y : EuclideanSpace ℝ (Fin l) | δ ≤ euclidQuad B y} :=
    measurableSet_le measurable_const (measurable_euclidQuad B)
  have hpre : T ⁻¹' {y : EuclideanSpace ℝ (Fin l) | δ ≤ euclidQuad B y} =
      {x : Fin l → ℝ | δ ≤ ∑ i : Fin l, hB.eigenvalues i * (x i ^ 2 - 1)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [euclidQuad_eigenbasis_sum B hB x]
  rw [hmap]
  change (((stdNormalPi l).map T) {y : EuclideanSpace ℝ (Fin l) |
    δ ≤ euclidQuad B y}).toReal ≤ _
  rw [Measure.map_apply hTmeas hset, hpre]
  exact gaussian_weighted_sq_sum_upper_tail hB.eigenvalues hb0 hb


/-- Lower tail of `⟪y, B y⟫ - tr B` for `y ~ stdGaussian` and Hermitian `B`. -/
theorem stdGaussian_euclidQuad_lower_tail {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    {b δ : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ i : Fin l, |b * hB.eigenvalues i| ≤ 1 / 4) :
    (stdGaussian (EuclideanSpace ℝ (Fin l))).real
        {y : EuclideanSpace ℝ (Fin l) | euclidQuad B y ≤ -δ} ≤
      Real.exp (-(b * δ) + 2 * b ^ 2 * ∑ i : Fin l, (hB.eigenvalues i) ^ 2) := by
  let T : (Fin l → ℝ) → EuclideanSpace ℝ (Fin l) :=
    fun x => ∑ i, x i • hB.eigenvectorBasis i
  have hTmeas : Measurable T := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_pi_apply i).smul_const (hB.eigenvectorBasis i)
  have hmap : stdGaussian (EuclideanSpace ℝ (Fin l)) =
      (stdNormalPi l).map T := by
    simpa [stdNormalPi, T] using (stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis)
  have hset : MeasurableSet
      {y : EuclideanSpace ℝ (Fin l) | euclidQuad B y ≤ -δ} :=
    measurableSet_le (measurable_euclidQuad B) measurable_const
  have hpre : T ⁻¹' {y : EuclideanSpace ℝ (Fin l) | euclidQuad B y ≤ -δ} =
      {x : Fin l → ℝ | ∑ i : Fin l, hB.eigenvalues i * (x i ^ 2 - 1) ≤ -δ} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [euclidQuad_eigenbasis_sum B hB x]
  rw [hmap]
  change (((stdNormalPi l).map T) {y : EuclideanSpace ℝ (Fin l) |
    euclidQuad B y ≤ -δ}).toReal ≤ _
  rw [Measure.map_apply hTmeas hset, hpre]
  exact gaussian_weighted_sq_sum_lower_tail hB.eigenvalues hb0 hb


/-- The spectral Gaussian law with covariance `1 + B`: in the eigenbasis of
`B`, coordinate `i` is multiplied by `√(1 + λ_i)`.  When `1 + B` is positive
semidefinite this is a Gaussian law with covariance `1 + B`. -/
noncomputable def eigenGaussianLaw {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (hB : B.IsHermitian) : Measure (EuclideanSpace ℝ (Fin l)) :=
  (stdNormalPi l).map (fun x : Fin l → ℝ =>
    ∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) •
      hB.eigenvectorBasis i)

instance isProbabilityMeasure_eigenGaussianLaw {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) :
    IsProbabilityMeasure (eigenGaussianLaw B hB) := by
  unfold eigenGaussianLaw
  infer_instance

lemma measurable_eigenGaussianLaw_map {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (hB : B.IsHermitian) :
    Measurable (fun x : Fin l → ℝ =>
      ∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) •
        hB.eigenvectorBasis i) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((measurable_const.mul (measurable_pi_apply i)).smul_const
    (hB.eigenvectorBasis i))

/-- Spectral expansion for the covariance-`1+B` Gaussian law: the centred
quadratic form `P(Y) - tr(B²)` is diagonal with coefficients `λ_i(1+λ_i)`. -/
lemma eigenGaussianLaw_euclidQuad_sub_energy {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i) (x : Fin l → ℝ) :
    euclidQuad B
        (∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) •
          hB.eigenvectorBasis i) -
        ∑ i : Fin l, (hB.eigenvalues i) ^ 2 =
      ∑ i : Fin l, (hB.eigenvalues i * (1 + hB.eigenvalues i)) * (x i ^ 2 - 1) := by
  set b := hB.eigenvectorBasis with hbdef
  let y : EuclideanSpace ℝ (Fin l) :=
    ∑ i, (Real.sqrt (1 + hB.eigenvalues i) * x i) • b i
  have hy : y = ∑ i, (Real.sqrt (1 + hB.eigenvalues i) * x i) • b i := rfl
  have hbapp : ∀ i, (Matrix.toEuclideanLin B) (b i) = hB.eigenvalues i • b i := by
    intro i
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toLpLin]
    simpa using hB.mulVec_eigenvectorBasis i
  have hinner : ∀ i j, ⟪b i, b j⟫_ℝ = if i = j then (1 : ℝ) else 0 :=
    fun i j => OrthonormalBasis.inner_eq_ite b i j
  have hexp : ⟪y, (Matrix.toEuclideanLin B) y⟫_ℝ =
      ∑ i, hB.eigenvalues i *
        ((Real.sqrt (1 + hB.eigenvalues i) * x i) ^ 2) := by
    calc ⟪y, (Matrix.toEuclideanLin B) y⟫_ℝ
        = ⟪y, ∑ i, (Real.sqrt (1 + hB.eigenvalues i) * x i) •
            ((Matrix.toEuclideanLin B) (b i))⟫_ℝ := by
            congr 1
            rw [hy, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul]
      _ = ⟪y, ∑ i, (Real.sqrt (1 + hB.eigenvalues i) * x i) •
            (hB.eigenvalues i • b i)⟫_ℝ := by simp_rw [hbapp]
      _ = ∑ i, ∑ j,
            (Real.sqrt (1 + hB.eigenvalues i) * x i) *
              ((Real.sqrt (1 + hB.eigenvalues j) * x j) *
                (hB.eigenvalues j * ⟪b i, b j⟫_ℝ)) := by
            rw [hy]
            simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
            simp only [starRingEnd_apply, star_trivial]
      _ = ∑ i, hB.eigenvalues i *
            ((Real.sqrt (1 + hB.eigenvalues i) * x i) ^ 2) := by
            simp_rw [hinner]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [ite_eq_left rfl]
              simp [sq]
              ring
            · intro j _ hji
              rw [ite_eq_right (Ne.symm hji)]
              ring
            · intro hi
              simp at hi
  have htrace : B.trace = ∑ i, hB.eigenvalues i := by
    simpa using hB.trace_eq_sum_eigenvalues
  have hsqrt : ∀ i, Real.sqrt (1 + hB.eigenvalues i) ^ 2 = 1 + hB.eigenvalues i :=
    fun i => Real.sq_sqrt (hpos i)
  unfold euclidQuad
  rw [hexp, htrace]
  simp_rw [mul_pow, hsqrt]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Upper tail of `P(Y) - tr(B²)` under the spectral covariance-`1+B`
Gaussian law. -/
theorem eigenGaussianLaw_euclidQuad_upper_tail {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i)
    {b δ : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ i : Fin l,
      |b * (hB.eigenvalues i * (1 + hB.eigenvalues i))| ≤ 1 / 4) :
    (eigenGaussianLaw B hB).real
        {y : EuclideanSpace ℝ (Fin l) |
          δ ≤ euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2} ≤
      Real.exp (-(b * δ) + 2 * b ^ 2 *
        ∑ i : Fin l, (hB.eigenvalues i * (1 + hB.eigenvalues i)) ^ 2) := by
  let T : (Fin l → ℝ) → EuclideanSpace ℝ (Fin l) :=
    fun x => ∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) •
      hB.eigenvectorBasis i
  have hTmeas : Measurable T := measurable_eigenGaussianLaw_map B hB
  have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin l) |
      δ ≤ euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2} :=
    measurableSet_le measurable_const ((measurable_euclidQuad B).sub measurable_const)
  have hpre : T ⁻¹' {y : EuclideanSpace ℝ (Fin l) |
      δ ≤ euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2} =
      {x : Fin l → ℝ | δ ≤ ∑ i : Fin l,
        (hB.eigenvalues i * (1 + hB.eigenvalues i)) * (x i ^ 2 - 1)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [eigenGaussianLaw_euclidQuad_sub_energy B hB hpos x]
  unfold eigenGaussianLaw
  change (((stdNormalPi l).map T) {y : EuclideanSpace ℝ (Fin l) |
    δ ≤ euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2}).toReal ≤ _
  rw [Measure.map_apply hTmeas hset, hpre]
  exact gaussian_weighted_sq_sum_upper_tail
    (fun i => hB.eigenvalues i * (1 + hB.eigenvalues i)) hb0 hb

/-- Lower tail of `P(Y) - tr(B²)` under the spectral covariance-`1+B`
Gaussian law. -/
theorem eigenGaussianLaw_euclidQuad_lower_tail {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i)
    {b δ : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ i : Fin l,
      |b * (hB.eigenvalues i * (1 + hB.eigenvalues i))| ≤ 1 / 4) :
    (eigenGaussianLaw B hB).real
        {y : EuclideanSpace ℝ (Fin l) |
          euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2 ≤ -δ} ≤
      Real.exp (-(b * δ) + 2 * b ^ 2 *
        ∑ i : Fin l, (hB.eigenvalues i * (1 + hB.eigenvalues i)) ^ 2) := by
  let T : (Fin l → ℝ) → EuclideanSpace ℝ (Fin l) :=
    fun x => ∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) •
      hB.eigenvectorBasis i
  have hTmeas : Measurable T := measurable_eigenGaussianLaw_map B hB
  have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin l) |
      euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2 ≤ -δ} :=
    measurableSet_le ((measurable_euclidQuad B).sub measurable_const) measurable_const
  have hpre : T ⁻¹' {y : EuclideanSpace ℝ (Fin l) |
      euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2 ≤ -δ} =
      {x : Fin l → ℝ | ∑ i : Fin l,
        (hB.eigenvalues i * (1 + hB.eigenvalues i)) * (x i ^ 2 - 1) ≤ -δ} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [eigenGaussianLaw_euclidQuad_sub_energy B hB hpos x]
  unfold eigenGaussianLaw
  change (((stdNormalPi l).map T) {y : EuclideanSpace ℝ (Fin l) |
    euclidQuad B y - ∑ i : Fin l, (hB.eigenvalues i) ^ 2 ≤ -δ}).toReal ≤ _
  rw [Measure.map_apply hTmeas hset, hpre]
  exact gaussian_weighted_sq_sum_lower_tail
    (fun i => hB.eigenvalues i * (1 + hB.eigenvalues i)) hb0 hb

end RieszChaos.ProofsB
