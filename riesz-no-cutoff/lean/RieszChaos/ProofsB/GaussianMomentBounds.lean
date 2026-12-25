module

public import RieszChaos.ProofsB.GaussianQuadraticReplace
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Polynomial moment bounds for the Gaussian reference vectors

Crude but explicit polynomial-in-`l` bounds for the second, fourth and sixth
moments of `stdGaussian` and of the spectral covariance-`1+B` law
`eigenGaussianLaw`.  They are obtained from the one-dimensional Gaussian
moments and the finite-sum power inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

section NormalPiMoments

variable {l : ℕ}

lemma integrable_pow_gaussianReal (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (gaussianReal 0 1) := by
  have htop : ((2 * k : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h : MemLp (id : ℝ → ℝ) (((2 * k : ℕ) : ENNReal)) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' ((2 * k : ℕ) : ENNReal) htop
  have h2 : Integrable (fun x : ℝ => ‖id x‖ ^ (2 * k)) (gaussianReal 0 1) :=
    MemLp.integrable_norm_pow (f := id) h (p := 2 * k) (by omega)
  have h3 : (fun x : ℝ => ‖id x‖ ^ (2 * k)) = fun x => x ^ (2 * k) := by
    funext x
    change |x| ^ (2 * k) = x ^ (2 * k)
    rw [pow_mul, sq_abs, ← pow_mul]
  rwa [h3] at h2

lemma stdNormalPi_coord_pow_integral (a : Fin l) (k : ℕ) :
    ∫ x : Fin l → ℝ, (x a) ^ k ∂(ProofsB.stdNormalPi l) =
      ∫ t : ℝ, t ^ k ∂(gaussianReal 0 1) := by
  classical
  let μ0 : Measure ℝ := gaussianReal 0 1
  have hpi : ProofsB.stdNormalPi l = Measure.pi (fun _ : Fin l => μ0) := rfl
  rw [hpi]
  let g : Fin l → ℝ → ℝ := fun i t => if i = a then t ^ k else 1
  have hfun : (fun x : Fin l → ℝ => (x a) ^ k) =
      fun x => ∏ i : Fin l, g i (x i) := by
    funext x
    rw [Finset.prod_eq_single a]
    · simp [g]
    · intro i _ hia; simp [g, hia]
    · intro ha; simp at ha
  rw [hfun, integral_fintype_prod_eq_prod (μ := fun _ : Fin l => μ0) (f := g)]
  rw [Finset.prod_eq_single a]
  · simp only [g, if_true]
    rfl
  · intro i _ hia
    simp [g, hia]
  · intro ha; simp at ha

lemma poly_sum_sq_pow_le (x : Fin l → ℝ) (m : ℕ) :
    (∑ i : Fin l, x i ^ 2) ^ (m + 1) ≤
      (l : ℝ) ^ m * ∑ i : Fin l, x i ^ (2 * (m + 1)) := by
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i : Fin l => x i ^ 2)
    (fun i _ => sq_nonneg (x i)) m
  have hcard : ((Finset.univ : Finset (Fin l)).card : ℝ) = (l : ℝ) := by simp
  have hpow : ∀ i : Fin l, (x i ^ 2) ^ (m + 1) = x i ^ (2 * (m + 1)) := by
    intro i
    rw [← pow_mul]
  simpa [hcard, hpow] using h

lemma stdNormalPi_sumSq_pow_le (m : ℕ) :
    ∫ x : Fin l → ℝ, (∑ i : Fin l, x i ^ 2) ^ (m + 1)
        ∂(ProofsB.stdNormalPi l) ≤
      (l : ℝ) ^ m * ((l : ℝ) *
        ∫ t : ℝ, t ^ (2 * (m + 1)) ∂(gaussianReal 0 1)) := by
  classical
  let μ0 : Measure ℝ := gaussianReal 0 1
  have hpi : ProofsB.stdNormalPi l = Measure.pi (fun _ : Fin l => μ0) := rfl
  have hcoord_int : ∀ i : Fin l,
      Integrable (fun x : Fin l → ℝ => x i ^ (2 * (m + 1))) (ProofsB.stdNormalPi l) := by
    intro i
    rw [hpi]
    exact integrable_comp_eval (μ := fun _ : Fin l => μ0) (i := i)
      (integrable_pow_gaussianReal (m + 1) (by omega))
  have hpoly_int : ∀ i : Fin l,
      Integrable (fun x : Fin l → ℝ => (x i ^ 2) ^ (m + 1)) (ProofsB.stdNormalPi l) := by
    intro i
    have hEq : (fun x : Fin l → ℝ => (x i ^ 2) ^ (m + 1)) =
        fun x => x i ^ (2 * (m + 1)) := by
      funext x; rw [← pow_mul]
    rw [hEq]; exact hcoord_int i
  have hsum_int : Integrable (fun x : Fin l → ℝ =>
      ∑ i : Fin l, (x i ^ 2) ^ (m + 1)) (ProofsB.stdNormalPi l) :=
    integrable_finset_sum_fn Finset.univ _ fun i _ => hpoly_int i
  have hR_int : Integrable (fun x : Fin l → ℝ =>
      (l : ℝ) ^ m * ∑ i : Fin l, x i ^ (2 * (m + 1))) (ProofsB.stdNormalPi l) :=
    (integrable_finset_sum_fn Finset.univ _ fun i _ => hcoord_int i).const_mul _
  have hL_int : Integrable (fun x : Fin l → ℝ =>
      (∑ i : Fin l, x i ^ 2) ^ (m + 1)) (ProofsB.stdNormalPi l) := by
    have hcont : Continuous (fun x : Fin l → ℝ => (∑ i : Fin l, x i ^ 2) ^ (m + 1)) := by
      fun_prop
    refine Integrable.mono' hR_int hcont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) _)]
    exact poly_sum_sq_pow_le x m
  have hmono := integral_mono hL_int hR_int (fun x => poly_sum_sq_pow_le x m)
  refine hmono.trans_eq ?_
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _ => hcoord_int i)]
  simp_rw [stdNormalPi_coord_pow_integral]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma stdNormalPi_sumSq_integrable (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun x : Fin l → ℝ => (∑ i : Fin l, x i ^ 2) ^ m)
      (ProofsB.stdNormalPi l) := by
  classical
  let μ0 : Measure ℝ := gaussianReal 0 1
  have hpi : ProofsB.stdNormalPi l = Measure.pi (fun _ : Fin l => μ0) := rfl
  have hcoord_int : ∀ i : Fin l,
      Integrable (fun x : Fin l → ℝ => x i ^ (2 * m)) (ProofsB.stdNormalPi l) := by
    intro i
    rw [hpi]
    exact integrable_comp_eval (μ := fun _ : Fin l => μ0) (i := i)
      (integrable_pow_gaussianReal m hm)
  have hR_int : Integrable (fun x : Fin l → ℝ =>
      (l : ℝ) ^ (m - 1) * ∑ i : Fin l, x i ^ (2 * m)) (ProofsB.stdNormalPi l) :=
    (integrable_finset_sum_fn Finset.univ _ fun i _ => hcoord_int i).const_mul _
  have hm' : m = (m - 1) + 1 := by omega
  have hcont : Continuous (fun x : Fin l → ℝ => (∑ i : Fin l, x i ^ 2) ^ m) := by
    fun_prop
  refine Integrable.mono' hR_int hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg
    (pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) _)]
  rw [hm']
  exact poly_sum_sq_pow_le x (m - 1)

lemma norm_toLp_sq (x : Fin l → ℝ) :
    ‖(WithLp.toLp 2 x : Euc l)‖ ^ 2 = ∑ i : Fin l, x i ^ 2 := by
  simpa [WithLp.ofLp_toLp] using
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x : Euc l)

/-- Moment bounds for `stdGaussian` in dimension `l`. -/
lemma stdGaussian_norm_pow2_moments (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun z : Euc l => ‖z‖ ^ (2 * m)) (stdGaussian (Euc l)) ∧
    ∫ z : Euc l, ‖z‖ ^ (2 * m) ∂(stdGaussian (Euc l)) ≤
      (l : ℝ) ^ m * ∫ t : ℝ, t ^ (2 * m) ∂(gaussianReal 0 1) := by
  classical
  let μ0 : Measure ℝ := gaussianReal 0 1
  have hmap : stdGaussian (Euc l) =
      Measure.map (WithLp.toLp 2) (Measure.pi (fun _ : Fin l => μ0)) := by
    simpa [μ0] using (ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin l)).symm
  have hpi : Measure.pi (fun _ : Fin l => μ0) = ProofsB.stdNormalPi l := rfl
  have hfun : (fun z : Euc l => ‖z‖ ^ (2 * m)) ∘ (WithLp.toLp 2) =
      fun x : Fin l → ℝ => (∑ i : Fin l, x i ^ 2) ^ m := by
    funext x
    change ‖(WithLp.toLp 2 x : Euc l)‖ ^ (2 * m) = _
    rw [pow_mul, norm_toLp_sq]
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin l → ℝ) → Euc l) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable
  have hmeas_g : AEStronglyMeasurable (fun z : Euc l => ‖z‖ ^ (2 * m))
      (stdGaussian (Euc l)) := by
    have hc : Continuous (fun z : Euc l => ‖z‖ ^ (2 * m)) := by fun_prop
    exact hc.aestronglyMeasurable
  have hmeas_gmap : AEStronglyMeasurable (fun z : Euc l => ‖z‖ ^ (2 * m))
      (Measure.map (WithLp.toLp 2) (Measure.pi (fun _ : Fin l => μ0))) := by
    simpa [← hmap] using hmeas_g
  have hcomp_int : Integrable ((fun z : Euc l => ‖z‖ ^ (2 * m)) ∘ WithLp.toLp 2)
      (Measure.pi (fun _ : Fin l => μ0)) := by
    rw [hfun, hpi]
    exact stdNormalPi_sumSq_integrable m hm
  refine ⟨?_, ?_⟩
  · rw [hmap]
    exact (integrable_map_measure hmeas_gmap hmeas_toLp.aemeasurable).2 hcomp_int
  · rw [hmap]
    rw [integral_map hmeas_toLp.aemeasurable hmeas_gmap]
    change (∫ x : Fin l → ℝ, ((fun z : Euc l => ‖z‖ ^ (2 * m)) ∘ WithLp.toLp 2) x
        ∂(Measure.pi (fun _ : Fin l => μ0))) ≤ _
    rw [hfun, hpi]
    have hm' : m = (m - 1) + 1 := by omega
    have hbound := stdNormalPi_sumSq_pow_le (l := l) (m - 1)
    rw [show m - 1 + 1 = m from by omega] at hbound
    refine hbound.trans_eq ?_
    have hpow : (l : ℝ) ^ m = (l : ℝ) ^ (m - 1) * l := by
      calc (l : ℝ) ^ m = (l : ℝ) ^ ((m - 1) + 1) := by
            congr 1
        _ = (l : ℝ) ^ (m - 1) * l := pow_succ _ _
    rw [hpow]
    ring

lemma norm_sq_sum_smul_orthonormal {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (c : ι → ℝ) :
    ‖∑ i, c i • b i‖ ^ 2 = ∑ i, (c i) ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  have hinner : ∀ i j : ι, ⟪b i, b j⟫_ℝ = if i = j then (1 : ℝ) else 0 :=
    fun i j => orthonormal_iff_ite.mp b.orthonormal i j
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [hinner i i]
    ring
  · intro j _ hji
    rw [hinner j i, if_neg hji]
    ring
  · intro hi; simp at hi

section EigenMoments

variable {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)

/-- The linear map defining `eigenGaussianLaw` in the eigenbasis. -/
def eigenVecMap (x : Fin l → ℝ) : Euc l :=
  ∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) • hB.eigenvectorBasis i

lemma eigenGaussianLaw_eq_map_eigenVecMap :
    ProofsB.eigenGaussianLaw B hB =
      (ProofsB.stdNormalPi l).map (eigenVecMap B hB) := rfl

lemma measurable_eigenVecMap : Measurable (eigenVecMap B hB) :=
  ProofsB.measurable_eigenGaussianLaw_map B hB

lemma norm_sq_eigenVecMap (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i)
    (x : Fin l → ℝ) :
    ‖eigenVecMap B hB x‖ ^ 2 =
      ∑ i : Fin l, (1 + hB.eigenvalues i) * x i ^ 2 := by
  have h := norm_sq_sum_smul_orthonormal hB.eigenvectorBasis
    (fun i : Fin l => Real.sqrt (1 + hB.eigenvalues i) * x i)
  rw [show eigenVecMap B hB x =
      ∑ i : Fin l, (Real.sqrt (1 + hB.eigenvalues i) * x i) •
        hB.eigenvectorBasis i from rfl] at *
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, Real.sq_sqrt (hpos i)]

lemma norm_sq_eigenVecMap_le (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i)
    (MB : ℝ) (hMB1 : 1 ≤ MB) (hMB : ∀ i : Fin l, |hB.eigenvalues i| ≤ MB)
    (x : Fin l → ℝ) :
    ‖eigenVecMap B hB x‖ ^ 2 ≤ (1 + MB) * ∑ i : Fin l, x i ^ 2 := by
  rw [norm_sq_eigenVecMap B hB hpos x]
  have hMBnn : 0 ≤ MB := le_trans zero_le_one hMB1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : 1 + hB.eigenvalues i ≤ 1 + MB := by
    have := (abs_le.mp (hMB i)).2
    linarith
  have hnn : 0 ≤ x i ^ 2 := sq_nonneg _
  calc (1 + hB.eigenvalues i) * x i ^ 2
      ≤ (1 + MB) * x i ^ 2 := by gcongr
    _ = (1 + MB) * x i ^ 2 := rfl

lemma eigenGaussianLaw_norm_pow2_moments
    (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i)
    (MB : ℝ) (hMB1 : 1 ≤ MB) (hMB : ∀ i : Fin l, |hB.eigenvalues i| ≤ MB)
    (m : ℕ) (hm : 1 ≤ m) :
    Integrable (fun y : Euc l => ‖y‖ ^ (2 * m))
        (ProofsB.eigenGaussianLaw B hB) ∧
    ∫ y : Euc l, ‖y‖ ^ (2 * m) ∂(ProofsB.eigenGaussianLaw B hB) ≤
      (1 + MB) ^ m * ((l : ℝ) ^ m *
        ∫ t : ℝ, t ^ (2 * m) ∂(gaussianReal 0 1)) := by
  classical
  have hmap_def := eigenGaussianLaw_eq_map_eigenVecMap B hB
  have hmeas_map : Measurable (eigenVecMap B hB) := measurable_eigenVecMap B hB
  have hnorm_bound : ∀ x : Fin l → ℝ,
      ‖eigenVecMap B hB x‖ ^ (2 * m) ≤
        (1 + MB) ^ m * (∑ i : Fin l, x i ^ 2) ^ m := by
    intro x
    rw [pow_mul]
    have h := norm_sq_eigenVecMap_le B hB hpos MB hMB1 hMB x
    have hnn : 0 ≤ ‖eigenVecMap B hB x‖ ^ 2 := sq_nonneg _
    rw [← mul_pow]
    exact pow_le_pow_left₀ hnn h m
  have hint_sum : Integrable (fun x : Fin l → ℝ => (∑ i : Fin l, x i ^ 2) ^ m)
      (ProofsB.stdNormalPi l) := stdNormalPi_sumSq_integrable m hm
  have hint_poly : Integrable (fun x : Fin l → ℝ =>
      (1 + MB) ^ m * (∑ i : Fin l, x i ^ 2) ^ m) (ProofsB.stdNormalPi l) :=
    hint_sum.const_mul _
  have hint_comp : Integrable (fun x : Fin l → ℝ =>
      ‖eigenVecMap B hB x‖ ^ (2 * m)) (ProofsB.stdNormalPi l) := by
    have hcont : Continuous (fun x : Fin l → ℝ => ‖eigenVecMap B hB x‖ ^ (2 * m)) := by
      have hlin : Continuous (eigenVecMap B hB) := by
        unfold eigenVecMap
        fun_prop
      fun_prop
    refine Integrable.mono' hint_poly hcont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hnorm_bound x
  have hmeas_g : AEStronglyMeasurable (fun y : Euc l => ‖y‖ ^ (2 * m))
      (ProofsB.eigenGaussianLaw B hB) := by
    have hc : Continuous (fun y : Euc l => ‖y‖ ^ (2 * m)) := by fun_prop
    exact hc.aestronglyMeasurable
  have hmeas_gmap : AEStronglyMeasurable (fun y : Euc l => ‖y‖ ^ (2 * m))
      (Measure.map (eigenVecMap B hB) (ProofsB.stdNormalPi l)) := by
    have h := hmeas_g
    rwa [hmap_def] at h
  refine ⟨?_, ?_⟩
  · rw [hmap_def]
    exact (integrable_map_measure hmeas_gmap hmeas_map.aemeasurable).2 hint_comp
  · rw [hmap_def]
    rw [integral_map hmeas_map.aemeasurable hmeas_gmap]
    have hmono := integral_mono hint_comp hint_poly (fun x => hnorm_bound x)
    rw [integral_const_mul] at hmono
    refine hmono.trans ?_
    have hA : 0 ≤ (1 + MB) ^ m := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hA
    have hbound := stdNormalPi_sumSq_pow_le (l := l) (m - 1)
    rw [show m - 1 + 1 = m from by omega] at hbound
    refine hbound.trans_eq ?_
    have hpow : (l : ℝ) ^ m = (l : ℝ) ^ (m - 1) * l := by
      calc (l : ℝ) ^ m = (l : ℝ) ^ ((m - 1) + 1) := by
            rw [show (m - 1) + 1 = m from by omega]
        _ = (l : ℝ) ^ (m - 1) * l := pow_succ _ _
    rw [hpow]
    ring

end EigenMoments


end NormalPiMoments

end

end RieszChaos
