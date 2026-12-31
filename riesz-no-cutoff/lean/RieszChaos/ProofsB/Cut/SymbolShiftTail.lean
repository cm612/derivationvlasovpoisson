module

public import RieszChaos.ProofsB.Cut.SymbolLocalLog

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Beyond the logarithmic cutoff, retain arbitrary powers of both the
cutoff and the original mark. The bound holds for all unit translations. -/
theorem cut_symbol_shift_tail {T : ℝ} {f : ℝ → Phase → ℝ} (hf : UniformSchwartz T f)
    (k m p n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ profileTimeInterval T, ∀ x y : Phase, ‖y-x‖ ≤ 1 →
      ∀ L : ℝ, 0 ≤ L → L ≤ japaneseBracket x ^ k →
      L^m * japaneseBracket x^p * ‖iteratedFDeriv ℝ n (f t) y‖ ≤ B := by
  let q := k*m+p
  obtain ⟨A,hA,H⟩ := hf.bound n q
  refine ⟨4^q*A,by positivity,?_⟩
  intro t ht x y hy L hL hLx
  have hxy := cut_symbol_bracket_shift (x := y) (y := x) (by rw [norm_sub_rev]; exact hy)
  have hx := (japaneseBracket_pos x).le
  have hb : L^m * japaneseBracket x^p ≤ 4^q*japaneseBracket y^q := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL hLx m) (pow_nonneg hx _)).trans ?_
    rw [← pow_mul, ← pow_add, ← mul_pow]
    exact pow_le_pow_left₀ hx hxy q
  refine (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (H t ht y) (by positivity)

theorem cut_symbol_shift_ratio {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hp : UniformPolynomialLogDerivativeBounds T f) :
    ∃ A ≥ 0, ∀ m p : ℕ, ∃ B ≥ 0, ∀ t ∈ profileTimeInterval T, ∀ x y : Phase,
      ‖y-x‖ ≤ 1 → ∀ L : ℝ, 0 < L → A*L*‖y-x‖ ≤ Real.log 2 →
      f t y ≤ 2*f t x + B / (L^m * japaneseBracket x^p) := by
  obtain ⟨k,A,hA,H⟩ := cut_symbol_log_local hf hp
  refine ⟨A,hA,?_⟩
  intro m p
  obtain ⟨B,hB,h⟩ := cut_symbol_shift_tail hf.schwartz k m p 0
  refine ⟨B,hB,?_⟩
  intro t ht x y hy L hL hsmall
  have hx := japaneseBracket_pos x
  rcases le_total (japaneseBracket x^k) L with hxL|hLx
  · have hlog : Real.log (f t y) ≤ Real.log 2 + Real.log (f t x) :=
      sub_le_iff_le_add.mp ((le_abs_self _).trans ((H t ht x y hy).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxL hA)
          (norm_nonneg _)).trans hsmall)))
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add,Real.exp_log (hf.positive t ht y),Real.exp_log (hf.positive t ht x),
      Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))
  · refine le_add_of_nonneg_of_le (by positivity [hf.positive t ht x]) ?_
    rw [le_div_iff₀ (by positivity),mul_comm]
    have hb := h t ht x y hy L hL.le hLx
    rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos (hf.positive t ht y)] at hb

end RieszChaos.ProofsB
