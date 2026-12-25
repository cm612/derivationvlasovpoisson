module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.PartitionLengths

/-! # Sum of the inner allowances on a longer interval (L6090–6103) -/

@[expose] public section

namespace ChaosF.Proofs

open S7

lemma out_allowance_scales {N : ℕ} (hN : 2 ≤ N) :
    scD N * scW N ^ (-(2 / 3 : ℝ)) ≤ scH N ∧ scH N ≤ scHm N ∧ scHm N ≤ sch1 N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  unfold scD scW scH scHm sch1 powScale
  rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  refine ⟨Real.rpow_le_rpow_of_exponent_le hn ?_, Real.rpow_le_rpow_of_exponent_le hn ?_,
    Real.rpow_le_rpow_of_exponent_le hn ?_⟩ <;> norm_num [eta]

lemma out_allowance_arith {H W h L p m : ℝ} (hw : 0 < W) (hwH : W ≤ H) (hH : H ≤ h)
    (hL : 0 ≤ L) (hp : 0 ≤ p) (hm : m * H ≤ 2 * h) :
    p * (h / H) + m * (p + L * (p * (1 + H / W))) ≤
      (3 + 4 * L) * (p * (1 + h / W)) := by
  have hHp := hw.trans_le hwH
  have hh := hHp.trans_le hH
  have h₁ : h / H ≤ h / W := div_le_div_of_nonneg_left hh.le hw hwH
  have h₂ : m ≤ 2 * (h / W) :=
    ((le_div_iff₀ hHp).mpr hm).trans (by rw [mul_div_assoc]; gcongr)
  have h₃ : m * (H / W) ≤ 2 * (h / W) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hm hw.le
  have h₄ : m * (1 + H / W) ≤ 4 * (h / W) := by linarith
  linarith only [mul_le_mul_of_nonneg_left h₁ hp, mul_le_mul_of_nonneg_left h₂ hp,
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hL hp), hp, mul_nonneg hL hp]

theorem out_allowance_sum {N : ℕ} (hN : 2 ≤ N) {h L : ℝ} (hH : scH N ≤ h) (hL : 0 ≤ L)
    (S : Finset ℕ) (hc : (S.card : ℝ) * scH N ≤ 2 * h) (f : ℕ → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ likelihoodScale N + L * pPlus (scH N) N) :
    likelihoodScale N * (h / scH N) ≤ likelihoodScale N * (h / scH N) + ∑ i ∈ S, f i ∧
    likelihoodScale N * (h / scH N) + ∑ i ∈ S, f i ≤ (3 + 4 * L) * pPlus h N := by
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i hi => (hf i hi).1), ?_⟩
  have hsum := Finset.sum_le_sum (s := S) fun i hi => (hf i hi).2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  apply (add_le_add le_rfl hsum).trans
  have hw := (out_allowance_scales hN).1
  unfold pPlus muPlus ChaosF.hc
  rw [min_eq_right hw, min_eq_right (hw.trans hH)]
  have hn : 0 < N := by omega
  exact out_allowance_arith (by unfold scD scW powScale; positivity) hw hH hL
    (by unfold likelihoodScale; positivity) hc

end ChaosF.Proofs
