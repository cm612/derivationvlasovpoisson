module

public import RieszChaos.ProofsB.SoftReverse.RvsGauCond

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

lemma rvs_D_pos {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : -1 < lam) :
    0 < 1 + (1 - p) * lam := by
  nlinarith [mul_nonneg hp0 (by linarith : (0 : ℝ) ≤ 1 + lam),
    mul_nonneg (sub_nonneg.2 hp1) (by linarith : (0 : ℝ) ≤ 1 + lam)]

/-- Gaussian identity `∫ exp(-rvsM h - rvsQuad h y) dγ(y) = 1` for `h` with eigenvalues `> -1`. -/
lemma rvs_gauss_one {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hl : ∀ i, -1 < lam i) :
    ∫ y, rexp (-rvsM h - rvsQuad h y) ∂(stdGaussian (RvsV m)) = 1 := by
  have hpos : ∀ i, 0 < 1 + lam i := fun i => by linarith [hl i]
  have hT : ∀ i, h.toLinearMap (b i) = lam i • b i := fun i => hb i
  have key := rvs_gauss_quad_int b h.toLinearMap lam hT hl 0
  simp only [ContinuousLinearMap.coe_coe, inner_zero_left, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Real.exp_zero, mul_one] at key
  have hint : ∫ y, rexp (-rvsM h - rvsQuad h y) ∂(stdGaussian (RvsV m))
      = ∫ y, (∏ i, (1 + lam i) ^ (1 / 2 : ℝ)) * rexp (-(1 / 2) * ⟪y, h y⟫)
        ∂(stdGaussian (RvsV m)) := by
    simp_rw [rvs_integrand_eq h b lam hb hpos]
  rw [hint, integral_const_mul, key, ← Finset.prod_mul_distrib]
  refine (Finset.prod_eq_one fun i _ => ?_)
  rw [← Real.rpow_add (hpos i)]
  norm_num

lemma rvs_mu_pos {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl : -1 < lam) :
    0 < 1 + p * lam / (1 + (1 - p) * lam) := by
  have hD := rvs_D_pos hp0 hp1 hl
  have hD0 : 1 + (1 - p) * lam ≠ 0 := hD.ne'
  have hmu : 1 + p * lam / (1 + (1 - p) * lam) = (1 + lam) / (1 + (1 - p) * lam) := by
    rw [eq_div_iff hD0, add_mul, div_mul_cancel₀ _ hD0]
    ring
  rw [hmu]
  exact div_pos (by linarith) hD

/-- Conditional Gaussian identity: with `hp (1 + (1-p) h) = p h` (so `hp = p h (1+(1-p)h)⁻¹`),
`∫ exp(-rvsM h - rvsQuad h (√p w + √(1-p) y)) dγ(y) = exp(-rvsM hp - rvsQuad hp w)`. -/
lemma rvs_gauss_cond {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hl : ∀ i, -1 < lam i)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : RvsV m →L[ℝ] RvsV m) (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h)
    (w : RvsV m) :
    ∫ y, rexp (-rvsM h - rvsQuad h (√p • w + √(1 - p) • y)) ∂(stdGaussian (RvsV m))
      = rexp (-rvsM hp - rvsQuad hp w) := by
  have hD : ∀ i, 0 < 1 + (1 - p) * lam i := fun i => rvs_D_pos hp0 hp1 (hl i)
  have hpos : ∀ i, 0 < 1 + lam i := fun i => by linarith [hl i]
  have hhw : ∀ u v, ⟪h u, v⟫ = ⟪u, h v⟫ := fun u v => hh u v
  have hsym : ∀ u v, ⟪v, h u⟫ = ⟪u, h v⟫ := fun u v => by
    rw [real_inner_comm]
    exact hhw u v
  have hpb : ∀ i, hp (b i) = (p * lam i / (1 + (1 - p) * lam i)) • b i := by
    intro i
    have h1 := congrArg (fun T : RvsV m →L[ℝ] RvsV m => T (b i)) hhp
    simp [hb, smul_smul] at h1
    have h2 : (1 + (1 - p) * lam i) • hp (b i) = (p * lam i) • b i := by
      rw [add_smul, one_smul]
      exact h1
    have hD0 := (hD i).ne'
    rw [← inv_smul_smul₀ hD0 (hp (b i)), h2, smul_smul]
    congr 1
    ring
  have hμpos : ∀ i, 0 < 1 + p * lam i / (1 + (1 - p) * lam i) :=
    fun i => rvs_mu_pos hp0 hp1 (hl i)
  have hs : (√p * √(1 - p)) ^ 2 = p * (1 - p) := by
    rw [mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt (by linarith)]
  have hsp : √p * √p = p := Real.mul_self_sqrt hp0
  have hsq : √(1 - p) * √(1 - p) = 1 - p := Real.mul_self_sqrt (by linarith)
  have hzq : ∀ y : RvsV m, ⟪√p • w + √(1 - p) • y, h (√p • w + √(1 - p) • y)⟫
      = p * ⟪w, h w⟫ + 2 * (√p * √(1 - p)) * ⟪w, h y⟫ + (1 - p) * ⟪y, h y⟫ := by
    intro y
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hsym w y]
    linear_combination ⟪w, h w⟫ * hsp + ⟪y, h y⟫ * hsq
  have hzexp : ∀ y : RvsV m, rexp (-(1 / 2) * ⟪√p • w + √(1 - p) • y, h (√p • w + √(1 - p) • y)⟫)
      = rexp (-(p / 2) * ⟪w, h w⟫) * rexp (-(1 / 2) * ⟪y, ((1 - p) • h) y⟫
          + ⟪(-(√p * √(1 - p))) • h w, y⟫) := by
    intro y
    rw [hzq y, ← Real.exp_add]
    congr 1
    simp [real_inner_smul_right, real_inner_smul_left, hhw w y]
    ring
  have hint : ∀ y : RvsV m, rexp (-rvsM h - rvsQuad h (√p • w + √(1 - p) • y))
      = (∏ i, (1 + lam i) ^ (1 / 2 : ℝ)) * (rexp (-(p / 2) * ⟪w, h w⟫)
          * rexp (-(1 / 2) * ⟪y, ((1 - p) • h) y⟫ + ⟪(-(√p * √(1 - p))) • h w, y⟫)) := by
    intro y
    rw [rvs_integrand_eq h b lam hb hpos, hzexp y]
  have hT' : ∀ i, ((1 - p) • h).toLinearMap (b i) = ((1 - p) * lam i) • b i := by
    intro i
    simp [hb, smul_smul]
  have hl' : ∀ i, -1 < (1 - p) * lam i := fun i => by linarith [hD i]
  have key := rvs_gauss_quad_int b ((1 - p) • h).toLinearMap (fun i => (1 - p) * lam i) hT' hl'
    ((-(√p * √(1 - p))) • h w)
  simp only [ContinuousLinearMap.coe_coe] at key
  beta_reduce at key
  have hcb : ∀ i, ⟪(-(√p * √(1 - p))) • h w, b i⟫ = (-(√p * √(1 - p))) * (lam i * ⟪w, b i⟫) := by
    intro i
    rw [real_inner_smul_left, hhw w (b i), hb i, real_inner_smul_right]
  simp only [hcb] at key
  have hq : ⟪w, h w⟫ = ∑ i, lam i * ⟪w, b i⟫ ^ 2 := rvs_coord_quad h.toLinearMap b lam hb w
  have hqp : ⟪w, hp w⟫ = ∑ i, (p * lam i / (1 + (1 - p) * lam i)) * ⟪w, b i⟫ ^ 2 :=
    rvs_coord_quad hp.toLinearMap b _ hpb w
  have hE : rexp (-(p / 2) * ⟪w, h w⟫) = ∏ i, rexp (-(p / 2) * (lam i * ⟪w, b i⟫ ^ 2)) := by
    rw [hq, Finset.mul_sum, Real.exp_sum]
  have hEp : rexp (-(1 / 2) * ⟪w, hp w⟫)
      = ∏ i, rexp (-(1 / 2) * ((p * lam i / (1 + (1 - p) * lam i)) * ⟪w, b i⟫ ^ 2)) := by
    rw [hqp, Finset.mul_sum, Real.exp_sum]
  rw [rvs_integrand_eq hp b _ hpb hμpos w, hEp]
  simp_rw [hint]
  rw [integral_const_mul, integral_const_mul, key, hE, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact rvs_cond_scalar p (lam i) (√p * √(1 - p)) (⟪w, b i⟫) hp0 hp1 (hl i) hs

end RieszChaos.ProofsB
