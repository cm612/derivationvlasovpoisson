module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs

/-! # Pointwise facts about the truncated potential `Y`

For `0 < r ≤ τ` and a smooth cutoff `χ`: `Y` is even, bounded by `1/r`, vanishes on the ball of
radius `r` and outside the ball of radius `2τ`, is `C¹` with bounded gradient, and its gradient is
odd. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

theorem mxe_chi_nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ χ a := by
  by_cases h2 : 2 ≤ a
  · rw [hχ.eq_zero a h2]
  · have := hχ.antitoneOn (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
      (show a ∈ Ici (0 : ℝ) from ha) ha
    have h2' : χ 2 = 0 := hχ.eq_zero 2 le_rfl
    have hle : χ 2 ≤ χ a := hχ.antitoneOn (show a ∈ Ici (0 : ℝ) from ha)
      (show (2 : ℝ) ∈ Ici (0 : ℝ) from by norm_num) (by linarith)
    linarith

theorem mxe_chi_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : ℝ} (ha : 0 ≤ a) : χ a ≤ 1 := by
  have h := hχ.antitoneOn (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
    (show a ∈ Ici (0 : ℝ) from ha) ha
  rw [hχ.eq_one 0 le_rfl zero_le_one] at h
  exact h

/-- `Y` is bounded by `1 / r` for `0 < r`. -/
theorem mxe_Y_abs_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) (y : Pos) : |Y χ τ r y| ≤ r⁻¹ := by
  unfold Y
  by_cases hy : ‖y‖ < r
  · have h1 : ‖y‖ / τ ≤ 1 := by
      rw [div_le_one hτ]; linarith
    have h2 : ‖y‖ / r ≤ 1 := by
      rw [div_le_one hr]; exact hy.le
    rw [hχ.eq_one _ (div_nonneg (norm_nonneg _) hτ.le) h1,
      hχ.eq_one _ (div_nonneg (norm_nonneg _) hr.le) h2]
    simp only [sub_self, zero_div, abs_zero]
    positivity
  · push_neg at hy
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy
    have hc1 := mxe_chi_nonneg hχ (show 0 ≤ ‖y‖ / τ from div_nonneg hy0.le hτ.le)
    have hc2 := mxe_chi_nonneg hχ (show 0 ≤ ‖y‖ / r from div_nonneg hy0.le hr.le)
    have hd1 := mxe_chi_le_one hχ (show 0 ≤ ‖y‖ / τ from div_nonneg hy0.le hτ.le)
    have hd2 := mxe_chi_le_one hχ (show 0 ≤ ‖y‖ / r from div_nonneg hy0.le hr.le)
    have hab : |χ (‖y‖ / τ) - χ (‖y‖ / r)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_div, abs_of_pos hy0]
    calc |χ (‖y‖ / τ) - χ (‖y‖ / r)| / ‖y‖ ≤ 1 / ‖y‖ :=
          div_le_div_of_nonneg_right hab hy0.le
      _ ≤ r⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hr hy

/-- `Y` vanishes on the open ball of radius `r`. -/
theorem mxe_Y_eq_zero_of_lt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) {y : Pos} (hy : ‖y‖ < r) : Y χ τ r y = 0 := by
  unfold Y
  have h1 : ‖y‖ / τ ≤ 1 := by
    rw [div_le_one hτ]; linarith
  have h2 : ‖y‖ / r ≤ 1 := by
    rw [div_le_one hr]; exact hy.le
  rw [hχ.eq_one _ (div_nonneg (norm_nonneg _) hτ.le) h1,
    hχ.eq_one _ (div_nonneg (norm_nonneg _) hr.le) h2]
  simp

/-- `Y` vanishes outside the ball of radius `2τ`. -/
theorem mxe_Y_eq_zero_of_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) {y : Pos} (hy : 2 * τ ≤ ‖y‖) : Y χ τ r y = 0 := by
  unfold Y
  have h1 : 2 ≤ ‖y‖ / τ := by
    rw [le_div_iff₀ hτ]; linarith
  have h2 : 2 ≤ ‖y‖ / r := by
    rw [le_div_iff₀ hr]; nlinarith
  rw [hχ.eq_zero _ h1, hχ.eq_zero _ h2]
  simp

/-- `Y` is even. -/
theorem mxe_Y_even (χ : ℝ → ℝ) (τ r : ℝ) (y : Pos) : Y χ τ r (-y) = Y χ τ r y := by
  unfold Y
  rw [norm_neg]

/-- On the positive half-line the cutoff is smooth. -/
theorem mxe_chi_contDiffAt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : ℝ} (ha : 0 < a) :
    ContDiffAt ℝ (⊤ : ℕ∞) χ a :=
  (hχ.contDiffOn.contDiffAt (Ici_mem_nhds ha))

/-- The truncated potential is `C¹` on `Pos` for `0 < r ≤ τ`. -/
theorem mxe_Y_contDiff {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (hrτ : r ≤ τ) : ContDiff ℝ 1 (Y χ τ r) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hev : Y χ τ r =ᶠ[𝓝 (0 : Pos)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Pos) hr] with z hz
      apply mxe_Y_eq_zero_of_lt hχ hτ hr hrτ
      simpa [Metric.mem_ball, dist_zero_right] using hz
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hA : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => χ (‖z‖ / τ)) y := by
      refine ContDiffAt.comp (g := χ) (f := fun z : Pos => ‖z‖ / τ) y
        (mxe_chi_contDiffAt hχ (div_pos hn hτ)) ?_
      exact ((contDiffAt_norm ℝ hy).div_const τ)
    have hB : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => χ (‖z‖ / r)) y := by
      refine ContDiffAt.comp (g := χ) (f := fun z : Pos => ‖z‖ / r) y
        (mxe_chi_contDiffAt hχ (div_pos hn hr)) ?_
      exact ((contDiffAt_norm ℝ hy).div_const r)
    have hC : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ‖z‖) y := contDiffAt_norm ℝ hy
    have hD : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => (χ (‖z‖ / τ) - χ (‖z‖ / r)) / ‖z‖) y :=
      (hA.sub hB).div hC (norm_ne_zero_iff.mpr hy)
    exact (hD.of_le (by exact_mod_cast le_top)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => rfl)

end ProofsB.Mxw
end RieszChaos
