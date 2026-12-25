module

public import ChaosF.Section3.Proofs.MxG1EB
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_fin_aux (a b X Z1 Z2 Q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X)
    (hZ1 : 0 ≤ Z1) (hZ2 : 0 ≤ Z2) (hQ : Z1 + Z2 ≤ Q) :
    a * (X * Z1) + b * (X * Z2) ≤ (a + b) * X * Q := by
  have h1 : (a + b) * X * (Z1 + Z2) ≤ (a + b) * X * Q :=
    mul_le_mul_of_nonneg_left hQ (mul_nonneg (add_nonneg ha hb) hX)
  have h2 : 0 ≤ a * X * Z2 := mul_nonneg (mul_nonneg ha hX) hZ2
  have h3 : 0 ≤ b * X * Z1 := mul_nonneg (mul_nonneg hb hX) hZ1
  have e : (a + b) * X * (Z1 + Z2) = a * (X * Z1) + b * (X * Z2) + (a * X * Z2 + b * X * Z1) := by ring
  linarith

lemma mx_partB (M : ℕ) : ∃ BC : ℝ, ∀ (vs W hh A0 bb ε κ₀ φ : ℝ) (x x' v : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ κ₀ → 0 ≤ φ →
    φ * ‖x - x'‖ ^ 2 ≤ κ₀ →
    -(BC * (1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) * mx_Tq hh A0 bb W ε x x' v ≤
      (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E vs W M v) -
        (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E vs W M v) := by
  obtain ⟨Cb, hCb0, hCb⟩ := mx_b_le
  obtain ⟨Cd, hCd0, hCd⟩ := mx_b_diff
  obtain ⟨CG, hCG0, hCG⟩ := mx_G_diff_le
  refine ⟨Cb * CG + Cd, fun vs W hh A0 bb ε κ₀ φ x x' v hW hW1 hvs hA hb hh0 hε hκ hφ hκ2 => ?_⟩
  have hΓ : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hc : 0 < mx_c W v := by unfold mx_c; positivity
  have hp : 0 < (mx_pw hh A0 bb W v) := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hp4 : (mx_pw hh A0 bb W v) ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
  have hc1 := mx_c_mul_sq_le hW v
  have hLg0 : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) := by
    linarith [mx_log_nonneg hε (ρ := 8 * hh) (by positivity)]
  have hK : ‖φ • (x - x')‖ = φ * ‖x - x'‖ := by rw [norm_smul, Real.norm_of_nonneg hφ]
  have hKd : ‖x - x'‖ * (φ * ‖x - x'‖) ≤ κ₀ := by
    have e : ‖x - x'‖ * (φ * ‖x - x'‖) = φ * ‖x - x'‖ ^ 2 := by ring
    linarith
  have hI0 : 0 ≤ (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => by split_ifs <;> norm_num)
  have hsc : √(mx_c W v) * ‖v‖ ≤ 1 := by
    have h1 : (√(mx_c W v) * ‖v‖) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hc.le]; exact hc1
    nlinarith [mul_nonneg (Real.sqrt_nonneg (mx_c W v)) (norm_nonneg v)]
  have hEvn : ∀ y : Pos, ‖y‖ ≤ 8 * hh →
      |inner ℝ (mx_G ε y) (mx_E vs W M v)| ≤ (1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * mx_c W v * ‖v‖) := by
    intro y hy
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mx_E_norm vs W M v hW hvs]
    exact mul_le_mul (mx_G_le_Lg hh0 hε y hy) le_rfl
      (mul_nonneg (mul_nonneg hΓ.le hc.le) (norm_nonneg _)) hLg0
  have hbz : ∀ y : Pos, 2 * (mx_pw hh A0 bb W v) < ‖y‖ →
      fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v (φ • (x - x')) = 0 := by
    intro y hy
    have h := hCb hh A0 bb W y v (φ • (x - x')) hW hW1 hA hb hh0
    rw [if_neg (not_le.2 hy), mul_zero] at h
    exact abs_nonpos_iff.1 h
  have hind1nn : (0:ℝ) ≤ (if ‖x‖ ≤ (mx_pw hh A0 bb W v) then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hind2nn : (0:ℝ) ≤ (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hP1 : 0 ≤ ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) :=
    div_nonneg (by positivity) (by linarith [norm_nonneg x])
  have hZ1 : 0 ≤ mx_c W v / (mx_pw hh A0 bb W v) * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := mul_nonneg (div_nonneg hc.le hp.le) hind2nn
  have hZ2 : 0 ≤ mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := mul_nonneg (div_nonneg hc.le hp.le) hI0
  have hQ2 : mx_c W v / (mx_pw hh A0 bb W v) * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) + mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) ≤ mx_Tq hh A0 bb W ε x x' v := by
    have hT : mx_Tq hh A0 bb W ε x x' v =
        ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ (mx_pw hh A0 bb W v) then (1:ℝ) else 0) +
          mx_c W v / (mx_pw hh A0 bb W v) * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) + mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := rfl
    rw [hT]
    linarith [mul_nonneg hP1 hind1nn]
  have hQ0 : 0 ≤ mx_Tq hh A0 bb W ε x x' v := by linarith
  have hX0 : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v := mul_nonneg (mul_nonneg hLg0 hκ) hΓ.le
  have hBC : 0 ≤ Cb * CG + Cd := add_nonneg (mul_nonneg hCb0 hCG0) hCd0
  -- the difference of the v-derivatives of om at x and x', paired with a G-value
  have hT1 : ∀ y : Pos, ‖y‖ ≤ 8 * hh →
      |((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) - (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) * inner ℝ (mx_G ε y) (mx_E vs W M v)| ≤
        Cd * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v * (mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))) := by
    intro y hy
    have hb1 := hCd hh A0 bb W x x' v (φ • (x - x')) hW hW1 hA hb hh0
    rw [hK] at hb1
    rw [abs_mul]
    have hn1 : 0 ≤ Cd * ‖x - x'‖ * √(mx_c W v) * (φ * ‖x - x'‖) / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd0 (norm_nonneg _))
        (Real.sqrt_nonneg _)) (mul_nonneg hφ (norm_nonneg _))) hp.le) hI0
    have hb2 := mul_le_mul hb1 (hEvn y hy) (abs_nonneg _) hn1
    have e : Cd * ‖x - x'‖ * √(mx_c W v) * (φ * ‖x - x'‖) / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) *
        ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * mx_c W v * ‖v‖)) =
        (Cd * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * (mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))))) *
          ((‖x - x'‖ * (φ * ‖x - x'‖)) * (√(mx_c W v) * ‖v‖)) := by ring
    have hfac : (‖x - x'‖ * (φ * ‖x - x'‖)) * (√(mx_c W v) * ‖v‖) ≤ κ₀ * 1 :=
      mul_le_mul hKd hsc (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hκ
    have hpos : 0 ≤ Cd * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * (mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))) :=
      mul_nonneg hCd0 (mul_nonneg (mul_nonneg hLg0 hΓ.le)
        (mul_nonneg (div_nonneg hc.le hp.le) hI0))
    calc _ ≤ _ := hb2
      _ = (Cd * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * (mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))))) *
          ((‖x - x'‖ * (φ * ‖x - x'‖)) * (√(mx_c W v) * ‖v‖)) := e
      _ ≤ (Cd * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * (mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))))) * (κ₀ * 1) :=
          mul_le_mul_of_nonneg_left hfac hpos
      _ = Cd * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v * (mx_c W v / (mx_pw hh A0 bb W v) * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))) := by ring
  -- the v-derivative of om at x paired with a difference of G-values, both points in the ball
  have hT2 : ∀ (hx : ‖x‖ ≤ 2 * (mx_pw hh A0 bb W v)) (hx' : ‖x'‖ ≤ 2 * (mx_pw hh A0 bb W v)),
      |(fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x - mx_G ε x') (mx_E vs W M v)| ≤
        Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v * (mx_c W v / (mx_pw hh A0 bb W v) * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by
    intro hx hx'
    rw [if_pos hx, abs_mul]
    rcases lt_or_ge ‖x‖ (mx_pw hh A0 bb W v) with hlt | hge
    · rw [mx_b_zero hh A0 bb W x v (φ • (x - x')) hW hW1 hA hb hh0 hlt, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hCb0 hCG0)
        (mul_nonneg (mul_nonneg (mul_nonneg hLg0 hκ) hΓ.le) (mul_nonneg (div_nonneg hc.le hp.le) zero_le_one))
    · have hG := hCG hh0 hε x x' (by linarith)
      have hb1 := hCb hh A0 bb W x v (φ • (x - x')) hW hW1 hA hb hh0
      rw [if_pos hx, mul_one, hK] at hb1
      have hin : |inner ℝ (mx_G ε x - mx_G ε x') (mx_E vs W M v)| ≤
          ‖mx_G ε x - mx_G ε x'‖ * (mx_Gam vs W M v * mx_c W v * ‖v‖) := by
        have h := abs_real_inner_le_norm (mx_G ε x - mx_G ε x') (mx_E vs W M v)
        rwa [mx_E_norm vs W M v hW hvs] at h
      have hin2 : |inner ℝ (mx_G ε x - mx_G ε x') (mx_E vs W M v)| ≤
          CG * (1 + Real.log (1 + 8 * hh / ε)) * ‖x - x'‖ / (ε + ‖x‖) *
            (mx_Gam vs W M v * mx_c W v * ‖v‖) :=
        hin.trans (mul_le_mul_of_nonneg_right hG (mul_nonneg (mul_nonneg hΓ.le hc.le) (norm_nonneg _)))
      have hb3 := mul_le_mul hb1 hin2 (abs_nonneg _)
        (mul_nonneg (mul_nonneg hCb0 (Real.sqrt_nonneg _)) (mul_nonneg hφ (norm_nonneg _)))
      have hcdiv : mx_c W v / (ε + ‖x‖) ≤ mx_c W v / (mx_pw hh A0 bb W v) :=
        div_le_div_of_nonneg_left hc.le hp (by linarith)
      have hfac : (‖x - x'‖ * (φ * ‖x - x'‖)) * (√(mx_c W v) * ‖v‖) ≤ κ₀ * 1 :=
        mul_le_mul hKd hsc (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hκ
      have hW0 : 0 ≤ Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
          (mx_c W v / (ε + ‖x‖))) :=
        mul_nonneg (mul_nonneg hCb0 hCG0)
          (mul_nonneg (mul_nonneg hLg0 hΓ.le) (div_nonneg hc.le (by linarith [norm_nonneg x])))
      calc _ ≤ _ := hb3
        _ = (Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
            (mx_c W v / (ε + ‖x‖)))) * ((‖x - x'‖ * (φ * ‖x - x'‖)) * (√(mx_c W v) * ‖v‖)) := by ring
        _ ≤ (Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
            (mx_c W v / (ε + ‖x‖)))) * (κ₀ * 1) := mul_le_mul_of_nonneg_left hfac hW0
        _ ≤ (Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
            (mx_c W v / (mx_pw hh A0 bb W v)))) * (κ₀ * 1) := by
          apply mul_le_mul_of_nonneg_right _ (by rw [mul_one]; exact hκ)
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCb0 hCG0)
          exact mul_le_mul_of_nonneg_left hcdiv (mul_nonneg hLg0 hΓ.le)
        _ = Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v * (mx_c W v / (mx_pw hh A0 bb W v) * 1)) := by
          ring
  have key : |(fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E vs W M v) -
      (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E vs W M v)| ≤
        (Cb * CG + Cd) * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) * mx_Tq hh A0 bb W ε x x' v := by
    rcases le_or_gt ‖x‖ (2 * (mx_pw hh A0 bb W v)) with hx | hx
    · have hx8 : ‖x‖ ≤ 8 * hh := by linarith
      rcases le_or_gt ‖x'‖ (2 * (mx_pw hh A0 bb W v)) with hx' | hx'
      · have hsplit : (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E vs W M v) -
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E vs W M v) =
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x - mx_G ε x') (mx_E vs W M v) +
              ((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) - (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) * inner ℝ (mx_G ε x') (mx_E vs W M v) := by
          rw [inner_sub_left]; ring
        rw [hsplit]
        have h1 := hT2 hx hx'
        have h2 := hT1 x' (by linarith)
        refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
        exact mx_fin_aux (Cb * CG) Cd ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) _ _ _
          (mul_nonneg hCb0 hCG0) hCd0 hX0 hZ1 hZ2 hQ2
      · have hsplit : (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E vs W M v) -
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E vs W M v) =
            ((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) - (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) * inner ℝ (mx_G ε x) (mx_E vs W M v) := by
          rw [hbz x' hx']; ring
        rw [hsplit]
        have h1 := hT1 x hx8
        have h3 := mx_fin_aux (Cb * CG) Cd ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) 0 _ _
          (mul_nonneg hCb0 hCG0) hCd0 hX0 le_rfl hZ2
          (by linarith [hQ2, hZ1] : (0:ℝ) + _ ≤ mx_Tq hh A0 bb W ε x x' v)
        simp only [mul_zero, zero_add] at h3
        exact h1.trans h3
    · have hz := hbz x hx
      rcases le_or_gt ‖x'‖ (2 * (mx_pw hh A0 bb W v)) with hx' | hx'
      · have hx'8 : ‖x'‖ ≤ 8 * hh := by linarith
        have hsplit : (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E vs W M v) -
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E vs W M v) =
            ((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) - (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) * inner ℝ (mx_G ε x') (mx_E vs W M v) := by
          rw [hz]; ring
        rw [hsplit]
        have h1 := hT1 x' hx'8
        have h3 := mx_fin_aux (Cb * CG) Cd ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) 0 _ _
          (mul_nonneg hCb0 hCG0) hCd0 hX0 le_rfl hZ2
          (by linarith [hQ2, hZ1] : (0:ℝ) + _ ≤ mx_Tq hh A0 bb W ε x x' v)
        simp only [mul_zero, zero_add] at h3
        exact h1.trans h3
      · have hz' := hbz x' hx'
        rw [hz, hz']
        simp only [zero_mul, sub_zero, abs_zero]
        exact mul_nonneg (mul_nonneg hBC hX0) hQ0
  have hB := neg_abs_le ((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E vs W M v) -
      (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E vs W M v))
  linarith [key, hB]


/-- Main estimate `a2` for the v-derivative of the gs-function: the difference of the
v-derivatives at `x` and `x'`, in direction `φ • (x - x')`, is bounded below by
`-C (1 + log(1 + 8hh/ε)) s2 κ₀ Γ · T`, where `T = mx_Tq hh A0 bb W ε x x' v`. -/
theorem mx_gs_a2 (M : ℕ) : ∃ C : ℝ, ∀ (vs W hh A0 bb ε s2 κ₀ φ : ℝ) (x x' v : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 → 0 ≤ κ₀ → 0 ≤ φ →
    φ * ‖x - x'‖ ^ 2 ≤ κ₀ →
    -(C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ * mx_Gam vs W M v) *
        mx_Tq hh A0 bb W ε x x' v ≤
      fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') v (φ • (x - x')) -
        fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 x' v') v (φ • (x - x')) := by
  obtain ⟨AC, hA⟩ := mx_partA M
  obtain ⟨BC, hB⟩ := mx_partB M
  refine ⟨AC + BC, fun vs W hh A0 bb ε s2 κ₀ φ x x' v hW hW1 hvs hA0 hb hh0 hε hs2 hκ hφ hκ2 => ?_⟩
  have hAp := hA vs W hh A0 bb ε κ₀ φ x x' v hW hW1 hvs hA0 hb hh0 hε hκ hφ hκ2
  have hBp := hB vs W hh A0 bb ε κ₀ φ x x' v hW hW1 hvs hA0 hb hh0 hε hκ hφ hκ2
  rw [mx_gs_fderiv_v vs W M hh A0 bb ε s2 hW hW1 hvs hA0 hb hh0 x v (φ • (x - x')),
    mx_gs_fderiv_v vs W M hh A0 bb ε s2 hW hW1 hvs hA0 hb hh0 x' v (φ • (x - x'))]
  have hs := mul_le_mul_of_nonneg_left (add_le_add hAp hBp) hs2
  linarith

end ChaosF.Proofs
