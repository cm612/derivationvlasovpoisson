module

public import ChaosF.Section4.Proofs.PairKernelSecant
public import ChaosF.Section7.Proofs.PthRegularKernel

/-! # A one-sided estimate for the fine kernel at nearby arguments -/

@[expose] public section

namespace ChaosF.Proofs

noncomputable def pth_work_profile (ε r : ℝ) : ℝ :=
  1 + if r ≤ 2*ε then Real.sqrt (ε/r) else 0

lemma pth_work_profile_one (ε r : ℝ) : 1 ≤ pth_work_profile ε r := by
  unfold pth_work_profile
  exact le_add_of_nonneg_right (by split <;> positivity)

lemma pth_work_profile_bound {ε r : ℝ} (he : 0 < ε) :
    (if r ≤ 2*ε then ε⁻¹^2*Real.sqrt (ε/r) else (r^2)⁻¹) ≤
      4 * pth_work_profile ε r * ((max ε r)^2)⁻¹ := by
  by_cases h : r ≤ 2*ε
  · have hr : 0 < max ε r := he.trans_le (le_max_left _ _)
    have hle := inv_anti₀ (by positivity : 0 < (max ε r)^2)
      (pow_le_pow_left₀ hr.le (max_le (by linarith) h : max ε r ≤ 2*ε) 2)
    rw [ite_eq_left h,inv_pow]
    have hinv : (ε^2)⁻¹ ≤ 4 * ((max ε r)^2)⁻¹ := by
      calc
        _ = 4 * ((2*ε)^2)⁻¹ := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hle (by norm_num)
    refine (mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)).trans ?_
    rw [mul_right_comm 4]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold pth_work_profile
    rw [ite_eq_left h]
    linarith
  · rw [ite_eq_right h,max_eq_right (by linarith : ε ≤ r)]
    exact le_mul_of_one_le_left (by positivity) (by linarith [pth_work_profile_one ε r])

end ChaosF.Proofs
