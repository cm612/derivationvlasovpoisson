module

public import RieszChaos.ProofsB.SoftReverse.RvsGsiCond

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Per-eigenvalue bound `c² ≤ 4 p² λ²` for `c = pλ/(1+(1−p)λ)`, `|λ| ≤ 1/8`. -/
lemma rvs_c_sq_le {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : |lam| ≤ 1 / 8) :
    (p * lam / (1 + (1 - p) * lam)) ^ 2 ≤ 4 * p ^ 2 * lam ^ 2 := by
  have hlo : -(1 / 8) ≤ lam := (abs_le.mp hlam).1
  have hq : (0 : ℝ) ≤ 1 - p := by linarith
  have hD : 7 / 8 ≤ 1 + (1 - p) * lam := by nlinarith
  have hD2 : 49 / 64 ≤ (1 + (1 - p) * lam) ^ 2 := by nlinarith
  rw [div_pow, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left hD2 (mul_nonneg (sq_nonneg p) (sq_nonneg lam))]

/-- `‖h_p‖²_HS ≤ 4 p² ‖h‖²_HS`. -/
lemma rvs_hp_HS_le_sq {m : ℕ} (h hp : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ 1 / 8)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h) :
    rvsHS hp ≤ 4 * p ^ 2 * rvsHS h := by
  have hl : ∀ i, -1 < lam i := fun i => by linarith [(abs_le.mp (hlam i)).1]
  have hpeig := rvs_hp_eig h b lam hb hl p hp0 hp1 hp hhp
  rw [rvs_HS_eq hp b (fun i => p * lam i / (1 + (1 - p) * lam i)) hpeig,
    rvs_HS_eq h b lam hb, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact rvs_c_sq_le hp0 hp1 (hlam i)

/-- Operator bound `‖h_p x‖ ≤ 2p ‖h x‖` for symmetric `h, h_p` with `‖h x‖ ≤ ‖x‖/8`. -/
lemma rvs_hp_norm_le {m : ℕ} (h hp : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric) (hhp_s : hp.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ 1 / 8)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h) (x : RvsV m) :
    ‖hp x‖ ≤ 2 * p * ‖h x‖ := by
  have hl : ∀ i, -1 < lam i := fun i => by linarith [(abs_le.mp (hlam i)).1]
  have hpeig := rvs_hp_eig h b lam hb hl p hp0 hp1 hp hhp
  have hsym : ∀ u v, ⟪h u, v⟫ = ⟪u, h v⟫ := fun u v => hh u v
  have hsymp : ∀ u v, ⟪hp u, v⟫ = ⟪u, hp v⟫ := fun u v => hhp_s u v
  -- squared norms in the eigenbasis
  have hn1 : ‖hp x‖ ^ 2 = ∑ i, ⟪b i, hp x⟫ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (hp x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hn2 : ‖h x‖ ^ 2 = ∑ i, ⟪b i, h x⟫ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (h x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hpi : ∀ i, ⟪b i, hp x⟫ = (p * lam i / (1 + (1 - p) * lam i)) * ⟪b i, x⟫ := by
    intro i
    rw [← hsymp (b i) x, hpeig i, real_inner_smul_left]
  have hhi : ∀ i, ⟪b i, h x⟫ = lam i * ⟪b i, x⟫ := by
    intro i
    rw [← hsym (b i) x, hb i, real_inner_smul_left]
  have hsq : ‖hp x‖ ^ 2 ≤ (2 * p * ‖h x‖) ^ 2 := by
    rw [hn1, mul_pow, mul_pow, hn2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hpi i, hhi i]
    have hc := rvs_c_sq_le hp0 hp1 (hlam i)
    have hx2 : 0 ≤ ⟪b i, x⟫ ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_right hc hx2
    nlinarith [this]
  have hrhs : 0 ≤ 2 * p * ‖h x‖ := by positivity
  nlinarith [norm_nonneg (hp x), sq_nonneg (‖hp x‖ - 2 * p * ‖h x‖)]

/-- Inner-product bound `|⟪x, h_p y⟫| ≤ p |⟪x, h y⟫| + 2p ‖h x‖ ‖h y‖`. -/
lemma rvs_hp_inner_le {m : ℕ} (h hp : RvsV m →L[ℝ] RvsV m)
    (hhp_s : hp.toLinearMap.IsSymmetric) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hnorm : ∀ x, ‖hp x‖ ≤ 2 * p * ‖h x‖)
    (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h) (x y : RvsV m) :
    |⟪x, hp y⟫| ≤ p * |⟪x, h y⟫| + 2 * p * ‖h x‖ * ‖h y‖ := by
  have h1 := congrArg (fun T : RvsV m →L[ℝ] RvsV m => T y) hhp
  simp only [ContinuousLinearMap.comp_apply] at h1
  have hI := congrArg (fun v => ⟪x, v⟫) (show hp y + (1 - p) • hp (h y) = p • h y by
    simpa [map_add, map_smul] using h1)
  simp only [inner_add_right, real_inner_smul_right] at hI
  have hs : ⟪x, hp (h y)⟫ = ⟪hp x, h y⟫ := (hhp_s x (h y)).symm
  rw [hs] at hI
  have hb1 : |⟪hp x, h y⟫| ≤ 2 * p * ‖h x‖ * ‖h y‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖⟪hp x, h y⟫‖ ≤ ‖hp x‖ * ‖h y‖ := norm_inner_le_norm _ _
      _ ≤ 2 * p * ‖h x‖ * ‖h y‖ := mul_le_mul_of_nonneg_right (hnorm x) (norm_nonneg _)
  have e : ⟪x, hp y⟫ = p * ⟪x, h y⟫ - (1 - p) * ⟪hp x, h y⟫ := by linarith
  rw [e]
  have hq : 0 ≤ 1 - p := by linarith
  calc |p * ⟪x, h y⟫ - (1 - p) * ⟪hp x, h y⟫|
      ≤ |p * ⟪x, h y⟫| + |(1 - p) * ⟪hp x, h y⟫| := abs_sub _ _
    _ = p * |⟪x, h y⟫| + (1 - p) * |⟪hp x, h y⟫| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hq]
    _ ≤ p * |⟪x, h y⟫| + 2 * p * ‖h x‖ * ‖h y‖ := by
        have : (1 - p) * |⟪hp x, h y⟫| ≤ 2 * p * ‖h x‖ * ‖h y‖ :=
          (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hb1
        linarith

end RieszChaos.ProofsB
