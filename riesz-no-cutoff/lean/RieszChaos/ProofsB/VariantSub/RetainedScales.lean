module

public import RieszChaos.Information.VariantPowerDefs

/-! # The retained dyadic scales have a uniform Riesz weight -/

@[expose] public section
namespace RieszChaos
open Finset

noncomputable def variantDyadicRadius (i : ℕ) : ℝ :=
  Real.exp (-((i:ℝ)+1)*Real.log 2)

/-- Every retained radius avoids the cutoff and contributes a uniformly
positive weight. The absent cutoff/exponent restrictions really disappear
when rho = 0 or alpha = 2. -/
theorem variant_retained_dyadic_weight {ell α ρ : ℝ}
    (ha : α ≤ 2) (hr : 0 ≤ ρ) {i : ℕ}
    (hi : ((i:ℝ)+1)*Real.log 2 ≤ variantMinExponent ell α ρ) :
    Real.exp (-ell) ≤ variantDyadicRadius i ∧
      ρ ≤ variantDyadicRadius i ∧
      Real.exp (-2) ≤ (variantDyadicRadius i) ^ (4-2*α) := by
  let L : ℝ := ((i:ℝ)+1)*Real.log 2
  have he : variantDyadicRadius i = Real.exp (-L) := by
    unfold variantDyadicRadius L
    congr 1
    ring
  have hL : L ≤ variantMinExponent ell α ρ := hi
  rw [he]
  refine ⟨Real.exp_le_exp.mpr (neg_le_neg (hL.trans (variantMinExponent_le_logm ..))), ?_, ?_⟩
  · by_cases hz : ρ = 0
    · rw [hz]; exact (Real.exp_pos _).le
    · have hp : 0 < ρ := lt_of_le_of_ne hr (Ne.symm hz)
      have H := hL.trans (variantMinExponent_le_log_inv hz)
      rw [one_div,Real.log_inv] at H
      exact (Real.log_le_iff_le_exp hp).mp (by linarith : Real.log ρ ≤ -L)
  · have hgap : (2-α)*L ≤ 1 := by
      by_cases hz : α = 2
      · simp [hz]
      · have hp : 0 < 2-α := sub_pos.mpr (lt_of_le_of_ne ha hz)
        have H := (le_div_iff₀ hp).mp (hL.trans (variantMinExponent_le_inv_sub hz))
        simpa [mul_comm] using H
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    apply Real.exp_le_exp.mpr
    linarith only [show (-L)*(4-2*α) = -2*((2-α)*L) by ring,hgap]

/-- Counting all retained dyadic shells gives the lower bound with the
whole effective logarithmic window, up to one missing shell. -/
theorem variant_retained_dyadic_sum {ell α ρ : ℝ}
    (ha : α ≤ 2) (hr : 0 ≤ ρ) :
    let q := variantMinExponent ell α ρ
    let n := ⌊q / Real.log 2⌋₊
    (n : ℝ)*Real.exp (-2) ≤
      ∑ i ∈ range n, (variantDyadicRadius i) ^ (4-2*α) := by
  dsimp only
  let q := variantMinExponent ell α ρ
  let n := ⌊q / Real.log 2⌋₊
  change (n : ℝ)*Real.exp (-2) ≤ ∑ i ∈ range n, _
  have he : (∑ _i ∈ range n, Real.exp (-2)) = (n : ℝ)*Real.exp (-2) := by
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [← he]
  apply sum_le_sum
  intro i hi
  have hil : i+1 ≤ n := mem_range.mp hi
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ q / Real.log 2 := by
    by_contra! hn
    have hz : n = 0 := Nat.floor_eq_zero.mpr (lt_trans hn (by norm_num))
    omega
  have hn : (n:ℝ) ≤ q/Real.log 2 := Nat.floor_le hq
  have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hil
  exact (variant_retained_dyadic_weight ha hr
    ((le_div_iff₀ hlog).mp (hi'.trans hn))).2.2

end RieszChaos
