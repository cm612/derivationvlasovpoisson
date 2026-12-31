module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# zsp_11: smooth cutoff and exponent algebra

Elementary facts used in the truncation `zsp_11_static_trunc`:
* `zsp11_h`: a smooth transition, `0` on `(-∞,1]`, `1` on `[2,∞)`, with bounded derivative;
* `zsp11_rpow_tail`: `x^(-p) ≤ a^(1/4) x^(-(p+1/4))` for `0 < x ≤ a`;
* `zsp11_rpow_shell`: `x^(-p) ≤ b^(-p)` for `0 < b ≤ x`, `p ≥ 0`.
-/

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter Topology

/-- The shifted smooth transition: `0` for `x ≤ 1`, `1` for `x ≥ 2`. -/
noncomputable def zsp11_h (x : ℝ) : ℝ := Real.smoothTransition (x - 1)

theorem zsp11_h_contDiff : ContDiff ℝ 1 zsp11_h :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)

theorem zsp11_h_nonneg (x : ℝ) : 0 ≤ zsp11_h x :=
  Real.smoothTransition.nonneg _

theorem zsp11_h_le_one (x : ℝ) : zsp11_h x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem zsp11_h_eq_zero {x : ℝ} (hx : x ≤ 1) : zsp11_h x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem zsp11_h_eq_one {x : ℝ} (hx : 2 ≤ x) : zsp11_h x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem zsp11_h_deriv_zero_of_lt {x : ℝ} (hx : x < 1) : deriv zsp11_h x = 0 := by
  have hev : zsp11_h =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact zsp11_h_eq_zero (le_of_lt hy)
  rw [hev.deriv_eq]
  simp

theorem zsp11_h_deriv_zero_of_gt {x : ℝ} (hx : 2 < x) : deriv zsp11_h x = 0 := by
  have hev : zsp11_h =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact zsp11_h_eq_one (le_of_lt hy)
  rw [hev.deriv_eq]
  simp

/-- The derivative of the cutoff is bounded. -/
theorem zsp11_h_deriv_two : deriv zsp11_h 2 = 0 := by
  have hc : ContinuousAt (deriv zsp11_h) 2 :=
    (zsp11_h_contDiff.continuous_deriv le_rfl).continuousAt
  have hlim : Tendsto (deriv zsp11_h) (𝓝[>] (2 : ℝ)) (𝓝 (deriv zsp11_h 2)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (deriv zsp11_h) (𝓝[>] (2 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx =>
      (zsp11_h_deriv_zero_of_gt hx).symm)
  exact tendsto_nhds_unique hlim hz

theorem zsp11_h_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |deriv zsp11_h x| ≤ M := by
  have hc : Continuous (deriv zsp11_h) :=
    zsp11_h_contDiff.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (1 : ℝ) 2
  · have := hM x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have h0 : deriv zsp11_h x = 0 := by
      rcases lt_or_ge x 1 with h1 | h1
      · exact zsp11_h_deriv_zero_of_lt h1
      · have h2 : 2 < x := by
          simp only [mem_Icc, not_and_or, not_le] at hx
          rcases hx with hx | hx
          · exact absurd h1 (not_le.mpr hx)
          · exact hx
        exact zsp11_h_deriv_zero_of_gt h2
    rw [h0, abs_zero]
    exact le_max_right _ _

/-- Tail of a negative power: for `0 < x ≤ a`, `x^(-p) ≤ a^(1/4) x^(-(p+1/4))`. -/
theorem zsp11_rpow_tail {x a p : ℝ} (hx : 0 < x) (hxa : x ≤ a) :
    x ^ (-p) ≤ a ^ (1 / 4 : ℝ) * x ^ (-(p + 1 / 4)) := by
  have h1 : x ^ (-p) = x ^ (1 / 4 : ℝ) * x ^ (-(p + 1 / 4)) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxa (by norm_num))
    (Real.rpow_nonneg hx.le _)

/-- Shell bound: for `0 < b ≤ x` and `p ≥ 0`, `x^(-p) ≤ b^(-p)`. -/
theorem zsp11_rpow_shell {x b p : ℝ} (hb : 0 < b) (hbx : b ≤ x) (hp : 0 ≤ p) :
    x ^ (-p) ≤ b ^ (-p) :=
  Real.rpow_le_rpow_of_nonpos hb hbx (by linarith)

/-- On the shell `x ≥ N^(-8)` (with `N ≥ 1`), `x^(-p) ≤ N^(8p)`. -/
theorem zsp11_rpow_N {x N p : ℝ} (hN : 1 ≤ N) (hx : (N : ℝ) ^ (-(8 : ℝ)) ≤ x) (hp : 0 ≤ p) :
    x ^ (-p) ≤ N ^ (8 * p) := by
  have hN0 : 0 < N := by linarith
  have hb : 0 < (N : ℝ) ^ (-(8 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  refine (zsp11_rpow_shell hb hx hp).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hN0.le]
  congr 1
  ring

end RieszChaos.ProofsB
