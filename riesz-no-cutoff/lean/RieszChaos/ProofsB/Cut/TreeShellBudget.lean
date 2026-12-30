module

public import RieszChaos.ProofsB.Cut.TreeShellIntegrated
public import RieszChaos.ProofsB.Cut.TreeShellRadial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The shell cap times its first moment has exponent (2d), uniformly
over the retained shells. -/
theorem cut_tree_shell_budget {r R d h : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hd : 0 ≤ d) (hh : 0 ≤ h) :
    ENNReal.ofReal (r^(-1+d)) * (ENNReal.ofReal ((2*r)^(1+d)) * ENNReal.ofReal h) ≤
      ENNReal.ofReal ((2:ℝ)^(1+d)) * ENNReal.ofReal (h*R^(2*d)) := by
  have hrr : 0 ≤ (2:ℝ)*r := by positivity
  have heq : r^(-1+d) * ((2*r)^(1+d)*h) = (2:ℝ)^(1+d)*(h*r^(2*d)) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
      show 2*d = (-1+d)+(1+d) by ring, Real.rpow_add hr (-1+d) (1+d)]
    ring
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hrr _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    heq, ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul' le_rfl
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr.le hrR (by positivity)) hh)

/-- Dimension and forest depth are capped by a fixed slot count. -/
theorem cut_tree_chart_uniform (ι : Type) [Fintype ι] {m q : ℕ}
    (hm : m ≤ q) (hc : Fintype.card ι ≤ q) :
    (2*4^m : ℝ≥0∞)^Module.finrank ℝ (ι → Pos) ≤ (2*4^q : ℝ≥0∞)^(3*q) := by
  have hr : Module.finrank ℝ (ι → Pos) ≤ 3*q := by
    have hdim : Module.finrank ℝ Pos = 3 := by simp [Pos]
    rw [Module.finrank_pi_fintype]
    simp_rw [hdim]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 3 hc
  have hbase : (2*4^m:ℝ≥0∞) ≤ 2*4^q :=
    mul_le_mul' le_rfl (pow_le_pow_right₀ (by norm_num) hm)
  have hq : (1:ℝ≥0∞) ≤ 2*4^q := by
    simpa only [one_mul] using
      mul_le_mul' (by norm_num : (1:ℝ≥0∞) ≤ 2) (one_le_pow₀ (by norm_num : (1:ℝ≥0∞) ≤ 4) (n := q))
  exact (pow_le_pow_left hbase _).trans (pow_le_pow_right₀ hq hr)

end RieszChaos.ProofsB
