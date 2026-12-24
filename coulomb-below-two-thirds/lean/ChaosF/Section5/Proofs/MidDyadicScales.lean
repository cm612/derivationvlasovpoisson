module
public import ChaosF.Section5.Proofs.MidDyadicCount

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- Two logarithmic index ranges for the actual frozen intermediate
shells and the averaging lags, using minimal dyadic stopping indices. -/
theorem mid_dyadic_scales (N : ℕ) (hN : 2≤N) :
    ∃ J K : ℕ, (J:ℝ)≤13*logScale N ∧ (K:ℝ)≤5*logScale N ∧
      scTau N/(2:ℝ)^J < (N:ℝ)^(-5:ℝ) ∧
      (∀ j<J,(N:ℝ)^(-5:ℝ)≤scTau N/(2:ℝ)^j ∧ scTau N/(2:ℝ)^j≤scTau N) ∧
      scTau N≤scH N*(2:ℝ)^K ∧ (∀ k<K,scH N*(2:ℝ)^k<scTau N) := by
  let R := scTau N
  let h := scH N
  let a := (N:ℝ)^(-5:ℝ)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN0 : (0:ℝ)<N := by positivity
  have hR : 0<R := Real.rpow_pos_of_pos hN0 _
  have hh : 0<h := Real.rpow_pos_of_pos hN0 _
  have ha : 0<a := Real.rpow_pos_of_pos hN0 _
  have hR1 : R≤1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [scTau,powScale,eta])
  have hha : (N:ℝ)^(-1:ℝ)≤h := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [scH,powScale,eta])
  have hhR : h≤R := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [scH,scTau,powScale,eta])
  obtain ⟨J₀,hJ₀,hJlog⟩ := mid_dyadic_count N 5 hN
  obtain ⟨K₀,hK₀,hKlog⟩ := mid_dyadic_count N 1 hN
  have hJcov : R/(2:ℝ)^J₀<a := by
    apply (div_lt_iff₀ (by positivity)).mpr
    dsimp [a]
    rw [Real.rpow_neg hN0.le,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    have hx : 1<((N:ℝ)^5)⁻¹*(2:ℝ)^J₀ := by
      rw [inv_mul_eq_div,lt_div_iff₀ (by positivity),one_mul]
      exact hJ₀
    exact hR1.trans_lt hx
  have hKcov : R≤h*(2:ℝ)^K₀ := by
    have h₁ : (N:ℝ)⁻¹≤h := by simpa [Real.rpow_neg_one] using hha
    have h₂ : 1≤(N:ℝ)⁻¹*(2:ℝ)^K₀ := by
      rw [inv_mul_eq_div,le_div_iff₀ hN0,one_mul]
      simpa using hK₀.le
    exact hR1.trans (h₂.trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
  obtain ⟨J,hJ,hLast,hPrev⟩ := mid_dyadic_down R a hR ha J₀ hJcov
  obtain ⟨K,hK,hEnd,hBefore⟩ := mid_dyadic_up h R hh hhR K₀ hKcov
  refine ⟨J,K,?_,?_,hLast,?_,hEnd,hBefore⟩
  · have hj : (J:ℝ)≤J₀ := by exact_mod_cast hJ
    exact hj.trans (by norm_num at hJlog ⊢; exact hJlog)
  · have hk : (K:ℝ)≤K₀ := by exact_mod_cast hK
    exact hk.trans (by norm_num at hKlog ⊢; exact hKlog)
  · intro j hj
    exact ⟨hPrev j hj,div_le_self hR.le (one_le_pow₀ (by norm_num))⟩

end ChaosF.Proofs
