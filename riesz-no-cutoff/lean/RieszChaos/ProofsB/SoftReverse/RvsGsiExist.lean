module

public import RieszChaos.ProofsB.SoftReverse.RvsGsiHp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Existence of the symmetric `h_p` with `h_p (1 + (1−p) h) = p h`, built on an eigenbasis of `h`
(`h_p b_i = p λ_i/(1+(1−p)λ_i) b_i`). -/
theorem rvs_hp_exists {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ 1 / 8)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ hp : RvsV m →L[ℝ] RvsV m, hp.toLinearMap.IsSymmetric ∧
      hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h := by
  have hl : ∀ i, -1 < lam i := fun i => by linarith [(abs_le.mp (hlam i)).1]
  let c : Fin m → ℝ := fun i => p * lam i / (1 + (1 - p) * lam i)
  have hD : ∀ i, (1 + (1 - p) * lam i) ≠ 0 := fun i => (rvs_D_pos hp0 hp1 (hl i)).ne'
  have hcD : ∀ i, (1 + (1 - p) * lam i) * c i = p * lam i := fun i => by
    simp only [c]
    field_simp [hD i]
  let hp : RvsV m →L[ℝ] RvsV m := ∑ i, (c i) • (innerSL ℝ (b i)).smulRight (b i)
  have hpx : ∀ x, hp x = ∑ i, (c i * ⟪b i, x⟫) • b i := by
    intro x
    simp [hp, smul_smul, real_inner_comm]
  have hpb : ∀ j, hp (b j) = c j • b j := by
    intro j
    rw [hpx, Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, b.norm_eq_one j, one_pow, mul_one]
    · intro i _ hij
      have horth : ⟪b i, b j⟫ = 0 := by
        have := (orthonormal_iff_ite.mp b.orthonormal) i j
        rwa [if_neg hij] at this
      rw [horth, mul_zero, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsym : hp.toLinearMap.IsSymmetric := by
    intro x y
    show ⟪hp x, y⟫ = ⟪x, hp y⟫
    rw [hpx x, hpx y, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    have := real_inner_comm (b i) x
    linear_combination (-(c i * ⟪b i, y⟫)) * this
  refine ⟨hp, hsym, ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  simp only [OrthonormalBasis.coe_toBasis]
  have e1 : (1 + (1 - p) • h) (b i) = (1 + (1 - p) * lam i) • b i := by
    simp [hb i, add_smul, smul_smul]
  show hp ((1 + (1 - p) • h) (b i)) = p • h (b i)
  rw [e1, map_smul, hpb i, hb i, smul_smul, smul_smul, hcD i]

end RieszChaos.ProofsB
