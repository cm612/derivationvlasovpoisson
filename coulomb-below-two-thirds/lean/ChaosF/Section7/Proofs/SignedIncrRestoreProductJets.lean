module

public import ChaosF.Section7.Proofs.SignedIncrAmplitudeProduct

@[expose] public section
namespace ChaosF.S7
open Set
open CoulombCutoff (Pos)

/-- In the product rule the inverse radius is paid once for each
derivative, irrespective of how the derivatives are distributed. -/
theorem signed_restore_product_jet_scale (f : Pos → ℝ) (g : Pos → Pos)
    (U : Set Pos) (hU : IsOpen U) (x : Pos) (hx : x ∈ U) (j : ℕ) (hj : j ≤ 2)
    (z B D : ℝ) (hz : 0 < z) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hfJ : ∀ k ≤ j, ‖iteratedFDeriv ℝ k f x‖ ≤ B*(z⁻¹)^k)
    (hgJ : ∀ k ≤ j, ‖iteratedFDeriv ℝ k g x‖ ≤ D*(z⁻¹)^k) :
    ‖iteratedFDeriv ℝ j (fun y => f y • g y) x‖ ≤ 4*B*D*(z⁻¹)^j := by
  have hInv : 0 ≤ z⁻¹ := inv_nonneg.mpr hz.le
  have hh := norm_iteratedFDerivWithin_smul_le hf hg hU.uniqueDiffOn hx
    (by exact_mod_cast hj : (j : WithTop ENat) ≤ 2)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at hh
  refine hh.trans ?_
  have hterm (k : ℕ) (hk : k ∈ Finset.range (j+1)) :
      ‖iteratedFDeriv ℝ k f x‖*‖iteratedFDeriv ℝ (j-k) g x‖ ≤ B*D*(z⁻¹)^j := by
    have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    refine (mul_le_mul (hfJ k hkj) (hgJ (j-k) (Nat.sub_le ..))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    calc
      _ = B*D*((z⁻¹)^k*(z⁻¹)^(j-k)) := by ring
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le hkj]
  calc
    _ ≤ ∑ k ∈ Finset.range (j+1), (j.choose k:ℝ)*(B*D*(z⁻¹)^j) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hterm k hk) (Nat.cast_nonneg _)
    _ = (2:ℝ)^j*(B*D*(z⁻¹)^j) := by
      rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
      norm_num
    _ ≤ _ := by
      have h2 : (2:ℝ)^j ≤ 4 := by interval_cases j <;> norm_num
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)

end ChaosF.S7
