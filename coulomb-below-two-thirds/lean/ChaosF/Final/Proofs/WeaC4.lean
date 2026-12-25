module

public import ChaosF.Final.Proofs.WeaCBase

/-! # Part W2: `wea_c4`, uniform bounds of the cut field and of the cut convolution of the current. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

theorem wea_c4 : ∀ (ζ : ℝ → ℝ), Cutoff ζ →
    ∀ (T pad C₀ c₀ K : ℝ), 0 < T → 0 < pad →
      ∃ C, 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ), ChaosData T pad C₀ c₀ f →
        ∀ (φ : ℝ → Phase → ℝ), WeakTest T pad K φ →
          ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ t ∈ Set.Icc 0 T, ∀ (x : Pos),
            ‖weaCutField ζ ε f t x‖ ≤ C ∧ |weaCutConv ζ ε (testCurrent f φ t) x| ≤ C := by
  intro ζ hζ T pad C₀ c₀ K hT hpad
  set I : ℝ := ∫ v : Pos, Real.exp (-(c₀ * ‖v‖)) with hI
  have hI0 : 0 ≤ I := integral_nonneg (fun v => (Real.exp_pos _).le)
  have h4 : 0 ≤ 4 * Real.pi + I := by linarith [Real.pi_pos]
  refine ⟨|C₀| * (4 * Real.pi + I) * I + |K| * |C₀| * I * (4 * Real.pi + I), ?_, ?_⟩
  · have a1 : 0 ≤ |C₀| * (4 * Real.pi + I) * I := mul_nonneg (mul_nonneg (abs_nonneg _) h4) hI0
    have a2 : 0 ≤ |K| * |C₀| * I * (4 * Real.pi + I) :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hI0) h4
    linarith
  intro f hf φ hφ ε hε _ t ht x
  have hc : 0 < c₀ := hf.c_pos
  have hC₀ : 0 < C₀ := hf.C_pos
  have hK : 0 < K := hφ.K_pos
  have htw : t ∈ paddedWindow T pad := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hE : Integrable (fun y : Pos => Real.exp (-(c₀ * ‖y‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hF : Integrable (fun y : Pos => (ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y
      + Real.exp (-(c₀ * ‖y‖))) := (wcb_ind_int x).1.add hE
  have hFint : ∫ y : Pos, ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y
      + Real.exp (-(c₀ * ‖y‖))) = 4 * Real.pi + I := by
    rw [integral_add (wcb_ind_int x).1 hE, (wcb_ind_int x).2]
  have hJ := wcb_J_bound hf hφ htw
  -- part 1: the cut field
  have hpt1 : ∀ z : Phase, ‖f t z • coreForce ζ ε (x - z.1)‖ ≤
      C₀ * (((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) z.1
        + Real.exp (-(c₀ * ‖z.1‖))) * Real.exp (-(c₀ * ‖z.2‖))) := by
    intro z
    have hfz := wcb_rho_pt hf htw z
    have hKz := wcb_coreForce_le hζ hε (x - z.1)
    have hkm := wcb_kernel_major hc x z.1
    have he2 : 0 < Real.exp (-(c₀ * ‖z.2‖)) := Real.exp_pos _
    have hr : 0 ≤ ‖x - z.1‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    rw [norm_smul]
    calc ‖f t z‖ * ‖coreForce ζ ε (x - z.1)‖
        ≤ (C₀ * (Real.exp (-(c₀ * ‖z.1‖)) * Real.exp (-(c₀ * ‖z.2‖)))) * ‖x - z.1‖ ^ (-2 : ℝ) :=
          mul_le_mul hfz hKz (norm_nonneg _) (mul_nonneg hC₀.le (by positivity))
      _ = C₀ * (Real.exp (-(c₀ * ‖z.2‖)) * (‖x - z.1‖ ^ (-2 : ℝ) * Real.exp (-(c₀ * ‖z.1‖)))) := by
          ring
      _ ≤ C₀ * (Real.exp (-(c₀ * ‖z.2‖)) * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) z.1
            + Real.exp (-(c₀ * ‖z.1‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkm he2.le) hC₀.le
      _ = _ := by ring
  have hmeas : Integrable (fun z : Phase => C₀ * (((ball x 1).indicator
      (fun y => ‖x - y‖ ^ (-2 : ℝ)) z.1 + Real.exp (-(c₀ * ‖z.1‖))) * Real.exp (-(c₀ * ‖z.2‖)))) := by
    rw [Measure.volume_eq_prod]
    exact ((hF.mul_prod hE).const_mul C₀)
  have hpart1 : ‖weaCutField ζ ε f t x‖ ≤ C₀ * (4 * Real.pi + I) * I := by
    unfold weaCutField
    have hb := norm_integral_le_of_norm_le hmeas (ae_of_all _ hpt1)
    have hval : ∫ z : Phase, C₀ * (((ball x 1).indicator
        (fun y => ‖x - y‖ ^ (-2 : ℝ)) z.1 + Real.exp (-(c₀ * ‖z.1‖))) * Real.exp (-(c₀ * ‖z.2‖)))
        = C₀ * (4 * Real.pi + I) * I := by
      have hP := integral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
        (fun y : Pos => (ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y
          + Real.exp (-(c₀ * ‖y‖))) (fun v : Pos => Real.exp (-(c₀ * ‖v‖)))
      rw [Measure.volume_eq_prod, integral_const_mul,
        show (∫ a : Phase, ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) a.1
          + Real.exp (-(c₀ * ‖a.1‖))) * Real.exp (-(c₀ * ‖a.2‖))
          ∂((volume : Measure Pos).prod volume)) = (∫ y : Pos, ((ball x 1).indicator
            (fun y => ‖x - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c₀ * ‖y‖)))) *
            (∫ v : Pos, Real.exp (-(c₀ * ‖v‖))) from hP, hFint, hI]
      ring
    linarith
  have hKC : K * C₀ ≤ |K| * |C₀| := (le_abs_self _).trans (abs_mul K C₀).le
  have hpart2 : |weaCutConv ζ ε (testCurrent f φ t) x| ≤ K * C₀ * I * (4 * Real.pi + I) := by
    rw [← Real.norm_eq_abs]
    unfold weaCutConv
    have hKC0 : 0 ≤ K * C₀ * I := mul_nonneg (mul_nonneg hK.le hC₀.le) hI0
    have hpt2 : ∀ y : Pos, ‖inner ℝ (coreForce ζ ε (x - y)) (testCurrent f φ t y)‖ ≤
        (K * C₀ * I) * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y
          + Real.exp (-(c₀ * ‖y‖))) := by
      intro y
      have hKy := wcb_coreForce_le hζ hε (x - y)
      have hJy : ‖testCurrent f φ t y‖ ≤ (K * C₀ * I) * Real.exp (-(c₀ * ‖y‖)) := hJ y
      have hkm := wcb_kernel_major hc x y
      have hr : 0 ≤ ‖x - y‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      calc ‖inner ℝ (coreForce ζ ε (x - y)) (testCurrent f φ t y)‖
          ≤ ‖coreForce ζ ε (x - y)‖ * ‖testCurrent f φ t y‖ := norm_inner_le_norm _ _
        _ ≤ ‖x - y‖ ^ (-2 : ℝ) * ((K * C₀ * I) * Real.exp (-(c₀ * ‖y‖))) :=
          mul_le_mul hKy hJy (norm_nonneg _) hr
        _ = (K * C₀ * I) * (‖x - y‖ ^ (-2 : ℝ) * Real.exp (-(c₀ * ‖y‖))) := by ring
        _ ≤ (K * C₀ * I) * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y
          + Real.exp (-(c₀ * ‖y‖))) := mul_le_mul_of_nonneg_left hkm hKC0
    have hb2 := norm_integral_le_of_norm_le (hF.const_mul (K * C₀ * I)) (ae_of_all _ hpt2)
    have hv2 : ∫ y : Pos, (K * C₀ * I) * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y
          + Real.exp (-(c₀ * ‖y‖))) = (K * C₀ * I) * (4 * Real.pi + I) := by
      rw [integral_const_mul, hFint]
    linarith
  have a1 : 0 ≤ |C₀| * (4 * Real.pi + I) * I := mul_nonneg (mul_nonneg (abs_nonneg _) h4) hI0
  have a2 : 0 ≤ |K| * |C₀| * I * (4 * Real.pi + I) :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hI0) h4
  have ha : C₀ * (4 * Real.pi + I) * I ≤ |C₀| * (4 * Real.pi + I) * I :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₀) h4) hI0
  have hb : K * C₀ * I * (4 * Real.pi + I) ≤ |K| * |C₀| * I * (4 * Real.pi + I) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hI0) h4
  exact ⟨by linarith, by linarith⟩

end ChaosF
