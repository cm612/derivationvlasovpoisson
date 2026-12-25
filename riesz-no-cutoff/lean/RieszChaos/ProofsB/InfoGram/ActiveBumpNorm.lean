module

public import RieszChaos.ProofsB.InfoGram.CenteredEntry

/-! # An unnormalised centered bump costs at most its raw second moment -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped RealInnerProductSpace

theorem infoGram_active_bump_norm (μ : Measure Phase) [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 0 < m) (a : Phase) (hpos : 0 < tbDen μ m a) :
    ‖infoGram_bumpLp μ m a‖ ≤ Real.sqrt (tbDen μ m a) := by
  have H := tb_normLp_inner μ hm (c:=a) (c':=a) hpos hpos (fun hn=>False.elim (hn rfl))
  rw [real_inner_self_eq_norm_sq] at H
  simp only [ite_true] at H
  have h : ‖tbNormLp μ m a‖ ≤ 1 := by
    have hnorm := norm_nonneg (tbNormLp μ m a)
    have hsq := sq_nonneg (tbW' μ m a)
    have hle : ‖tbNormLp μ m a‖^2 ≤ (1:ℝ)^2 := by nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2≠0) (by norm_num : (0:ℝ) ≤ 1) hle
  rw [infoGram_bumpLp_rescale μ m a hpos,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h

end RieszChaos.ProofsB
