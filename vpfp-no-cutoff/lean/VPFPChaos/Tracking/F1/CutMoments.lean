module

public import VPFPChaos.Tracking.F1.CutLintegral

/-!
# Block F1: moment bounds for the truncated inverse-distance kernel

This file assembles the moment constants and the uniform bounds on the moments
`∫ trkF1_cut N (x - y)^k dν(y)` (`k = 1, 2, 4`) for `ν = marginalX (initialMeasure fIn)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The first/second truncated-kernel moment constant (depends only on `C, m`). -/
noncomputable def trkF1_cutK1 (C m : ℝ) : ℝ :=
  C * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1
    + 3 * volume.real (Metric.ball (0 : Pos) 1) * (1 / 3 + 1 / (m - 3)))

/-- The fourth truncated-kernel moment constant, multiplied by `N`. -/
noncomputable def trkF1_cutK4 (C m : ℝ) : ℝ :=
  C * (3 * volume.real (Metric.ball (0 : Pos) 1) * 2
    + 3 * volume.real (Metric.ball (0 : Pos) 1) * (1 / 3 + 1 / (m - 3)))

/-- Nonnegativity of the first/second moment constant for `m > 3`. -/
theorem trkF1_cutK1_nonneg {C m : ℝ} (hC : 0 ≤ C) (hm : 3 < m) :
    0 ≤ trkF1_cutK1 C m := by
  have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hm3 : 0 ≤ 1 / 3 + 1 / (m - 3) := by
    have : 0 < m - 3 := by linarith
    positivity
  unfold trkF1_cutK1
  positivity

/-- Nonnegativity of the fourth moment constant for `m > 3`. -/
theorem trkF1_cutK4_nonneg {C m : ℝ} (hC : 0 ≤ C) (hm : 3 < m) :
    0 ≤ trkF1_cutK4 C m := by
  have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hm3 : 0 ≤ 1 / 3 + 1 / (m - 3) := by
    have : 0 < m - 3 := by linarith
    positivity
  unfold trkF1_cutK4
  positivity

/-- Uniform bounds on the first, second and fourth truncated-kernel moments along the
spatial marginal of the initial measure. -/
theorem trkF1_cut_moment_bounds_fixed {fIn : Phase → ℝ} (hfm : Measurable fIn)
    {C m : ℝ} (hC : 0 ≤ C) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (C * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))) :
    0 ≤ trkF1_cutK1 C m ∧ 0 ≤ trkF1_cutK4 C m ∧
      (∀ (N : ℕ), 0 < N → ∀ x : Pos,
        (∫⁻ y : Pos, ENNReal.ofReal (trkF1_cut N (x - y))
          ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal (trkF1_cutK1 C m)) ∧
      (∀ (N : ℕ), 0 < N → ∀ x : Pos,
        (∫⁻ y : Pos, ENNReal.ofReal ((trkF1_cut N (x - y)) ^ 2)
          ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal (trkF1_cutK1 C m)) ∧
      (∀ (N : ℕ), 0 < N → ∀ x : Pos,
        (∫⁻ y : Pos, ENNReal.ofReal ((trkF1_cut N (x - y)) ^ 4)
          ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal (trkF1_cutK4 C m * (N : ℝ))) := by
  classical
  have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  set B : ℝ := 3 * volume.real (Metric.ball (0 : Pos) 1) * (1 / 3 + 1 / (m - 3)) with hBdef
  have hB : 0 ≤ B := by
    rw [hBdef]
    have hsum : 0 ≤ 1 / 3 + 1 / (m - 3) := by
      have : 0 < m - 3 := by linarith
      positivity
    positivity
  have hdec := trkF1_decay_volume_le m hm
  set A1 : ℝ := 3 * volume.real (Metric.ball (0 : Pos) 1) * 1 with hA1def
  have hA1 : 0 ≤ A1 := by rw [hA1def]; positivity
  set A4 : ℝ := 3 * volume.real (Metric.ball (0 : Pos) 1) * 2 with hA4def
  have hA4 : 0 ≤ A4 := by rw [hA4def]; positivity
  have hdecB : (∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume)
      ≤ ENNReal.ofReal B := by
    simpa only [B] using hdec
  have hK1eq : trkF1_cutK1 C m = C * (A1 + B) := by
    rw [trkF1_cutK1, hA1def, hBdef]
  have hK4eq : trkF1_cutK4 C m = C * (A4 + B) := by
    rw [trkF1_cutK4, hA4def, hBdef]
  have hK1 : 0 ≤ trkF1_cutK1 C m := by rw [hK1eq]; exact mul_nonneg hC (add_nonneg hA1 hB)
  have hK4 : 0 ≤ trkF1_cutK4 C m := by rw [hK4eq]; exact mul_nonneg hC (add_nonneg hA4 hB)
  refine ⟨hK1, hK4, ?_, ?_, ?_⟩
  · intro N hN x
    rw [hK1eq]
    have hred := trkF1_cut_lintegral_reduction hfm hC hm hρ N hN 1 (by norm_num) x
    have hnear := trkF1_lintegral_near_one_le N hN
    have hnearA : (∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 1 else 0)) ∂volume)
        ≤ ENNReal.ofReal A1 := by simpa only [A1] using hnear
    have hsumle := add_le_add hnearA hdecB
    have hmul := mul_le_mul_of_nonneg_left hsumle
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal C)
    have hEq : ENNReal.ofReal C * (ENNReal.ofReal A1 + ENNReal.ofReal B)
        = ENNReal.ofReal (C * (A1 + B)) := by
      rw [← ENNReal.ofReal_add hA1 hB, ← ENNReal.ofReal_mul hC]
    have hmain := hred.trans (hmul.trans (le_of_eq hEq))
    simpa only [pow_one] using hmain
  · intro N hN x
    rw [hK1eq]
    have hred := trkF1_cut_lintegral_reduction hfm hC hm hρ N hN 2 (by norm_num) x
    have hnear := trkF1_lintegral_near_two_le N hN
    have hnearA : (∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 2 else 0)) ∂volume)
        ≤ ENNReal.ofReal A1 := by simpa only [A1] using hnear
    have hsumle := add_le_add hnearA hdecB
    have hmul := mul_le_mul_of_nonneg_left hsumle
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal C)
    refine hred.trans (hmul.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hA1 hB, ← ENNReal.ofReal_mul hC]
  · intro N hN x
    rw [hK4eq]
    have hred := trkF1_cut_lintegral_reduction hfm hC hm hρ N hN 4 (by norm_num) x
    have hnear := trkF1_lintegral_near_four_le N hN
    have hnearA : (∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 4 else 0)) ∂volume)
        ≤ ENNReal.ofReal (A4 * (N : ℝ)) := by
      have hEq : A4 * (N : ℝ) = 3 * volume.real (Metric.ball (0 : Pos) 1) * (2 * (N : ℝ)) := by
        rw [hA4def]; ring
      rw [hEq]; exact hnear
    have hsumle := add_le_add hnearA hdecB
    have hmul := mul_le_mul_of_nonneg_left hsumle
      (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal C)
    refine hred.trans (hmul.trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hA4 (Nat.cast_nonneg N)) hB,
      ← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ?_
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hBN : B ≤ B * (N : ℝ) := le_mul_of_one_le_right hB hN1
    have hdiff : A4 * (N : ℝ) + B ≤ A4 * (N : ℝ) + B * (N : ℝ) :=
      add_le_add (le_refl (A4 * (N : ℝ))) hBN
    have hCdiff : C * (A4 * (N : ℝ) + B) ≤ C * (A4 * (N : ℝ) + B * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiff hC
    have heq : C * (A4 * (N : ℝ) + B * (N : ℝ)) = C * (A4 + B) * (N : ℝ) := by ring
    rwa [heq] at hCdiff


/-- Existential form of the uniform truncated-kernel moment bounds. -/
theorem trkF1_cut_moment_bounds {fIn : Phase → ℝ} (hfm : Measurable fIn)
    {C m : ℝ} (hC : 0 ≤ C) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (C * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))) :
    ∃ K1 K2 K4 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ K4 ∧
      (∀ (N : ℕ), 0 < N → ∀ x : Pos,
        (∫⁻ y : Pos, ENNReal.ofReal (trkF1_cut N (x - y))
          ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal K1) ∧
      (∀ (N : ℕ), 0 < N → ∀ x : Pos,
        (∫⁻ y : Pos, ENNReal.ofReal ((trkF1_cut N (x - y)) ^ 2)
          ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal K2) ∧
      (∀ (N : ℕ), 0 < N → ∀ x : Pos,
        (∫⁻ y : Pos, ENNReal.ofReal ((trkF1_cut N (x - y)) ^ 4)
          ∂(marginalX (initialMeasure fIn))) ≤ ENNReal.ofReal (K4 * (N : ℝ))) := by
  obtain ⟨hK1, hK4, h1, h2, h4⟩ := trkF1_cut_moment_bounds_fixed hfm hC hm hρ
  exact ⟨trkF1_cutK1 C m, trkF1_cutK1 C m, trkF1_cutK4 C m, hK1, hK1, hK4, h1, h2, h4⟩


end VPFPChaos.Tracking.F1
