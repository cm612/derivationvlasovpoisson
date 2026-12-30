module

public import RieszChaos.ProofsB.Cut.TriTubeShell
public import RieszChaos.ProofsB.S2.S2SpeedInt

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped Interval

/-- Splitting at saturation gives the exponent `3 - 4*p` for the
two-switch speed weight. -/
theorem cut_tri_radial_integral {θ p : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hp : 1 ≤ p) :
    (∫ y in (0 : ℝ)..1, y ^ 2 * max y θ ^ (-4 * p)) ≤
      (1 / 3 + 1 / (4 * p - 3)) * θ ^ (3 - 4 * p) := by
  let F := fun y : ℝ => y ^ 2 * max y θ ^ (-4 * p)
  have hF : Continuous F := (continuous_id.pow 2).mul
    ((continuous_id.max continuous_const).rpow_const
      (fun y => Or.inl ((hθ.trans_le (le_max_right y θ)).ne')))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable 0 θ) (hF.intervalIntegrable θ 1)]
  have hbelow : (∫ y in (0 : ℝ)..θ, F y) = θ ^ (3 - 4 * p) / 3 := by
    calc
      _ = ∫ y in (0 : ℝ)..θ, y ^ 2 * θ ^ (-4 * p) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hθ.le] at hy
        simp [F, max_eq_right hy.2]
      _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_pow]
        norm_num
        rw [div_mul_eq_mul_div, ← Real.rpow_natCast θ 3, ← Real.rpow_add hθ]
        ring_nf
  have habove : (∫ y in θ..(1 : ℝ), F y) =
      (θ ^ (3 - 4 * p) - 1) / (4 * p - 3) := by
    calc
      _ = ∫ y in θ..(1 : ℝ), y ^ (2 - 4 * p) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hθ1] at hy
        dsimp [F]
        rw [max_eq_left hy.1, ← Real.rpow_natCast y 2, ← Real.rpow_add (hθ.trans_le hy.1)]
        ring_nf
      _ = _ := by
        have hni : (0 : ℝ) ∉ uIcc θ 1 := by
          rw [uIcc_of_le hθ1]
          exact fun h => hθ.not_ge h.1
        rw [integral_rpow (Or.inr ⟨by linarith, hni⟩), Real.one_rpow]
        rw [show 2 - 4 * p + 1 = 3 - 4 * p by ring]
        have hp' : 4 * p - 3 ≠ 0 := by linarith
        have hp'' : 3 - 4 * p ≠ 0 := by linarith
        field_simp [hp', hp'']
        ring
  rw [hbelow, habove]
  have hd : 0 < 4 * p - 3 := by linarith
  have hstep := div_le_div_of_nonneg_right
    (show θ ^ (3 - 4 * p) - 1 ≤ θ ^ (3 - 4 * p) by linarith) hd.le
  calc
    _ ≤ θ ^ (3 - 4 * p) / 3 + θ ^ (3 - 4 * p) / (4 * p - 3) := add_le_add le_rfl hstep
    _ = _ := by ring

/-- A single annulus is bounded by the same saturation-scale factor. -/
theorem cut_tri_shell_speed_power {θ U p : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hU : 0 ≤ U) (hp : 1 ≤ p) :
    U * max U θ ^ (-2 * p) ≤ θ ^ (3 - 4 * p) := by
  have hlast : θ ^ (1 - 2 * p) ≤ θ ^ (3 - 4 * p) :=
    Real.rpow_le_rpow_of_exponent_ge hθ hθ1 (by linarith)
  refine le_trans ?_ hlast
  by_cases h : U ≤ θ
  · rw [max_eq_right h]
    calc
      _ ≤ θ * θ ^ (-2 * p) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hθ.le _)
      _ = _ := by nth_rw 1 [← Real.rpow_one θ]; rw [← Real.rpow_add hθ]; ring_nf
  have hu : θ ≤ U := le_of_lt (lt_of_not_ge h)
  rw [max_eq_left hu]
  calc
    _ = U ^ (1 - 2 * p) := by
      nth_rw 1 [← Real.rpow_one U]
      rw [← Real.rpow_add (hθ.trans_le hu)]
      ring_nf
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hθ hu (by linarith)

end RieszChaos.ProofsB
