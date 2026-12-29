module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-- The linear encounter admits a positive lower bound on every symmetric interval
containing `[-1, 1]`. The longitudinal contribution integrates to zero. -/
theorem varSup_loss_model_integral_lower (α : ℝ) (e W A : Pos)
    (he : ‖e‖ = 1) (heW : ⟪e, W⟫_ℝ = 0) (hA : 0 < ⟪A, e⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 1 ≤ R →
      c ≤ ∫ s in (-R)..R, ⟪A, rieszKernel α (e + s • W)⟫_ℝ := by
  have hnorm_sq (s : ℝ) : ‖e + s • W‖ ^ 2 = 1 + s ^ 2 * ‖W‖ ^ 2 := by
    rw [norm_add_sq_real]
    simp [he, real_inner_smul_right, heW, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcurve (s : ℝ) : e + s • W ≠ 0 := by
    intro hzero
    have hs := hnorm_sq s
    rw [hzero, norm_zero] at hs
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg ‖W‖)]
  have hnorm_even (s : ℝ) : ‖e + (-s) • W‖ = ‖e + s • W‖ := by
    have hs : ‖e + (-s) • W‖ ^ 2 = ‖e + s • W‖ ^ 2 := by
      rw [hnorm_sq, hnorm_sq, neg_sq]
    exact le_antisymm (le_of_sq_le_sq hs.le (norm_nonneg _))
      (le_of_sq_le_sq hs.ge (norm_nonneg _))
  let k (s : ℝ) : ℝ := ‖e + s • W‖ ^ (-(1 + α))
  let g (s : ℝ) : ℝ := k s * ⟪A, e⟫_ℝ
  let q (s : ℝ) : ℝ := k s * (s * ⟪A, W⟫_ℝ)
  have hk : Continuous k := by
    have hn : Continuous (fun s : ℝ => ‖e + s • W‖) := by fun_prop
    exact hn.rpow_const (fun s => Or.inl (norm_ne_zero_iff.mpr (hcurve s)))
  have hg : Continuous g := hk.mul continuous_const
  have hq : Continuous q := hk.mul (continuous_id.mul continuous_const)
  have hg_pos (s : ℝ) : 0 < g s :=
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hcurve s)) _) hA
  have hq_odd (s : ℝ) : q (-s) = -q s := by
    unfold q k
    rw [hnorm_even]
    simp only [neg_mul, mul_neg]
  have hq_int (R : ℝ) : (∫ s in (-R)..R, q s) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -R) (b := R) (f := q)
    rw [neg_neg] at h
    simp only [hq_odd, intervalIntegral.integral_neg] at h
    linarith
  have hsplit (s : ℝ) : ⟪A, rieszKernel α (e + s • W)⟫_ℝ = g s + q s := by
    rw [rieszKernel_of_ne_zero α (hcurve s), real_inner_smul_right, inner_add_right,
      real_inner_smul_right]
    exact mul_add _ _ _
  refine ⟨∫ s in (-(1 : ℝ))..1, g s, ?_, ?_⟩
  · apply intervalIntegral.integral_pos (by norm_num) hg.continuousOn
    · exact fun s _ => (hg_pos s).le
    · exact ⟨0, by norm_num, hg_pos 0⟩
  · intro R hR
    simp only [hsplit, intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      (hq.intervalIntegrable _ _), hq_int, add_zero]
    exact intervalIntegral.integral_mono_interval (neg_le_neg hR) (by norm_num) hR
      (ae_of_all _ fun s => (hg_pos s).le) (hg.intervalIntegrable _ _)

end RieszChaos.ProofsB
