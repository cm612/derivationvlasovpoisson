module

public import ChaosF.Section3.Proofs.MxG2C3
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_g2_fin_aux (a b X Z1 Z2 Q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X)
    (hZ1 : 0 ≤ Z1) (hZ2 : 0 ≤ Z2) (hQ : Z1 + Z2 ≤ Q) :
    a * (X * Z1) + b * (X * Z2) ≤ (a + b) * X * Q := by
  have h1 : (a + b) * X * (Z1 + Z2) ≤ (a + b) * X * Q :=
    mul_le_mul_of_nonneg_left hQ (mul_nonneg (add_nonneg ha hb) hX)
  have h2 : 0 ≤ a * X * Z2 := mul_nonneg (mul_nonneg ha hX) hZ2
  have h3 : 0 ≤ b * X * Z1 := mul_nonneg (mul_nonneg hb hX) hZ1
  have e : (a + b) * X * (Z1 + Z2) = a * (X * Z1) + b * (X * Z2) + (a * X * Z2 + b * X * Z1) := by ring
  linarith

theorem mx_g2_partB (M : ℕ) : ∃ BC : ℝ, ∀ (vs W Wr hh A0 bb ε κ₀ φ : ℝ) (x x' v : Pos),
    0 < W → W ≤ 1 → 0 < Wr → Wr ≤ W → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ κ₀ → 0 ≤ φ →
    φ * ‖x - x'‖ ^ 2 ≤ κ₀ →
    -(BC * (1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) * mx_Tq2 hh A0 bb W Wr ε x x' v ≤
      (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
        (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) := by
  obtain ⟨Cb, hCb0, hCb⟩ := mx_g2_bsing
  obtain ⟨Cd, hCd0, hCd⟩ := mx_g2_bdiff
  obtain ⟨CG, hCG0, hCG⟩ := mx_G_diff_le
  refine ⟨Cb * CG + Cd, fun vs W Wr hh A0 bb ε κ₀ φ x x' v hW hW1 hWr hWWr hvs hA hb hh0 hε hκ hφ hκ2 => ?_⟩
  have hΓ : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hcr : 0 < mx_c Wr v := by unfold mx_c; positivity
  have hp : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hp4 : mx_pw hh A0 bb W v ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    linarith [mx_log_nonneg hε (ρ := 8 * hh) (by positivity)]
  have hK : ‖φ • (x - x')‖ = φ * ‖x - x'‖ := by rw [norm_smul, Real.norm_of_nonneg hφ]
  have hK2 : φ * ‖x - x'‖ * ‖x - x'‖ ≤ κ₀ := by
    have e : φ * ‖x - x'‖ * ‖x - x'‖ = φ * ‖x - x'‖ ^ 2 := by ring
    linarith
  have hI0 : 0 ≤ (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => by split_ifs <;> norm_num)
  have hsq : √(mx_c Wr v) * √(mx_c Wr v) = mx_c Wr v := Real.mul_self_sqrt hcr.le
  have hsn : 0 ≤ √(mx_c Wr v) := Real.sqrt_nonneg _
  have hLgΓ : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v := mul_nonneg hLg0 hΓ.le
  have hind2 : (0:ℝ) ≤ (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hind1 : (0:ℝ) ≤ (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hcp : 0 ≤ mx_c Wr v / mx_pw hh A0 bb W v := div_nonneg hcr.le hp.le
  have hP1 : 0 ≤ ‖v‖ ^ 2 * mx_c Wr v ^ 2 / (ε + ‖x‖) :=
    div_nonneg (by positivity) (by positivity)
  have hQ2 : mx_c Wr v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
      mx_c Wr v / mx_pw hh A0 bb W v *
        (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) ≤
      mx_Tq2 hh A0 bb W Wr ε x x' v := by
    have hT : mx_Tq2 hh A0 bb W Wr ε x x' v =
        ‖v‖ ^ 2 * mx_c Wr v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
          mx_c Wr v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
          mx_c Wr v / mx_pw hh A0 bb W v *
            (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := rfl
    rw [hT]
    linarith [mul_nonneg hP1 hind1]
  have hQ0 : 0 ≤ mx_Tq2 hh A0 bb W Wr ε x x' v := by
    have := mul_nonneg (mul_nonneg hcp hind2) le_rfl
    have := mul_nonneg hcp hI0
    have := mul_nonneg hP1 hind1
    have hT : mx_Tq2 hh A0 bb W Wr ε x x' v =
        ‖v‖ ^ 2 * mx_c Wr v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
          mx_c Wr v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
          mx_c Wr v / mx_pw hh A0 bb W v *
            (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := rfl
    rw [hT]
    nlinarith [mul_nonneg hcp hind2]
  have hbz : ∀ y : Pos, 2 * mx_pw hh A0 bb W v < ‖y‖ →
      fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v (φ • (x - x')) = 0 := by
    intro y hy
    have h := hCb hh A0 bb W Wr y v (φ • (x - x')) hW hW1 hA hb hh0 hWr hWWr
    rw [if_neg (not_le.2 hy), mul_zero] at h
    exact abs_nonpos_iff.1 h
  -- the cutoff-derivative times the (E-paired) G-value, for any point in the ball
  have hT1 : ∀ y : Pos, ‖y‖ ≤ 8 * hh →
      |(fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x')) -
          fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε y) (mx_E2 vs W Wr M v)| ≤
        Cd * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v *
          (mx_c Wr v / mx_pw hh A0 bb W v * ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by
    intro y hy
    have hb1 := hCd hh A0 bb W Wr x x' v (φ • (x - x')) hW hW1 hA hb hh0 hWr hWWr
    rw [hK] at hb1
    rw [abs_mul]
    have hE := mx_g2_hEvn vs W Wr M hh A0 ε hW hWr hWWr hvs hh0 hε y v hy
    have hnn : 0 ≤ Cd * ‖x - x'‖ * √(mx_c Wr v) * (φ * ‖x - x'‖) / mx_pw hh A0 bb W v *
        (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd0 (norm_nonneg _)) hsn)
        (mul_nonneg hφ (norm_nonneg _))) hp.le) hI0
    have hb2 := mul_le_mul hb1 hE (abs_nonneg _) hnn
    have hN1 : 0 ≤ Cd * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v) := mul_nonneg hCd0 hLgΓ
    have hIp : 0 ≤ (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) / mx_pw hh A0 bb W v :=
      div_nonneg hI0 hp.le
    have hu' : ‖x - x'‖ * (φ * ‖x - x'‖) ≤ κ₀ := by
      have e : ‖x - x'‖ * (φ * ‖x - x'‖) = φ * ‖x - x'‖ * ‖x - x'‖ := by ring
      linarith
    calc _ ≤ _ := hb2
      _ = Cd * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v) *
            ((‖x - x'‖ * (φ * ‖x - x'‖)) * (√(mx_c Wr v) * √(mx_c Wr v))) *
            ((∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) /
              mx_pw hh A0 bb W v) := by ring
      _ = Cd * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v) *
            ((‖x - x'‖ * (φ * ‖x - x'‖)) * mx_c Wr v) *
            ((∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) /
              mx_pw hh A0 bb W v) := by rw [hsq]
      _ ≤ Cd * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v) * (κ₀ * mx_c Wr v) *
            ((∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) /
              mx_pw hh A0 bb W v) := by
          apply mul_le_mul_of_nonneg_right _ hIp
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' hcr.le) hN1
      _ = Cd * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v *
            (mx_c Wr v / mx_pw hh A0 bb W v * ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by ring
  have hLgΓ' : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := hLg0
  have hX0 : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v := mul_nonneg (mul_nonneg hLg0 hκ) hΓ.le
  have hT2 : ∀ (hx : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v) (hx' : ‖x'‖ ≤ 2 * mx_pw hh A0 bb W v),
      |(fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) *
          inner ℝ (mx_G ε x - mx_G ε x') (mx_E2 vs W Wr M v)| ≤
        Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v *
          (mx_c Wr v / mx_pw hh A0 bb W v * 1)) := by
    intro hx hx'
    rw [abs_mul]
    rcases lt_or_ge ‖x‖ (mx_pw hh A0 bb W v) with hlt | hge
    · rw [mx_b_zero hh A0 bb W x v (φ • (x - x')) hW hW1 hA hb hh0 hlt, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hCb0 hCG0) (mul_nonneg hX0 (mul_nonneg hcp zero_le_one))
    · have hG := hCG hh0 hε x x' (by linarith)
      have hb1 := hCb hh A0 bb W Wr x v (φ • (x - x')) hW hW1 hA hb hh0 hWr hWWr
      rw [if_pos hx, mul_one, hK] at hb1
      have hin : |inner ℝ (mx_G ε x - mx_G ε x') (mx_E2 vs W Wr M v)| ≤
          (CG * (1 + Real.log (1 + 8 * hh / ε)) * ‖x - x'‖ / (ε + ‖x‖)) * (mx_Gam vs W M v * √(mx_c Wr v)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hG (mx_g2_E2n vs W Wr M v hW hWr hWWr hvs) (norm_nonneg _)
          (div_nonneg (mul_nonneg (mul_nonneg hCG0 hLg0) (norm_nonneg _)) (by linarith [norm_nonneg x])))
      have hcd : mx_c Wr v / (ε + ‖x‖) ≤ mx_c Wr v / mx_pw hh A0 bb W v :=
        div_le_div_of_nonneg_left hcr.le hp (by linarith)
      have hb3 := mul_le_mul hb1 hin (abs_nonneg _)
        (mul_nonneg (mul_nonneg hCb0 hsn) (mul_nonneg hφ (norm_nonneg _)))
      calc _ ≤ _ := hb3
        _ = Cb * CG * (((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v)) * (√(mx_c Wr v) * √(mx_c Wr v)) *
              (φ * ‖x - x'‖ * ‖x - x'‖) / (ε + ‖x‖) := by ring
        _ = Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v) * mx_c Wr v *
              (φ * ‖x - x'‖ * ‖x - x'‖) / (ε + ‖x‖) := by rw [hsq]
        _ = (Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v)) *
              (mx_c Wr v / (ε + ‖x‖)) * (φ * ‖x - x'‖ * ‖x - x'‖) := by ring
        _ ≤ (Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v)) *
              (mx_c Wr v / mx_pw hh A0 bb W v) * κ₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcd (mul_nonneg (mul_nonneg hCb0 hCG0) hLgΓ))
              hK2 (mul_nonneg (mul_nonneg hφ (norm_nonneg _)) (norm_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg hCb0 hCG0) hLgΓ) hcp)
        _ = Cb * CG * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v *
              (mx_c Wr v / mx_pw hh A0 bb W v * 1)) := by ring
  have hQx : ∀ hx : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v,
      mx_c Wr v / mx_pw hh A0 bb W v * 1 +
        mx_c Wr v / mx_pw hh A0 bb W v * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))
        ≤ mx_Tq2 hh A0 bb W Wr ε x x' v := by
    intro hx
    have h := hQ2
    rw [if_pos hx] at h
    linarith
  have hZ2 : 0 ≤ mx_c Wr v / mx_pw hh A0 bb W v * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
    mul_nonneg hcp hI0
  have hZ1 : 0 ≤ mx_c Wr v / mx_pw hh A0 bb W v * 1 := mul_nonneg hcp zero_le_one
  have hBC : 0 ≤ Cb * CG + Cd := add_nonneg (mul_nonneg hCb0 hCG0) hCd0
  have key : |(fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
      (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v)| ≤
        (Cb * CG + Cd) * ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) * mx_Tq2 hh A0 bb W Wr ε x x' v := by
    rcases le_or_gt ‖x‖ (2 * mx_pw hh A0 bb W v) with hx | hx
    · rcases le_or_gt ‖x'‖ (2 * mx_pw hh A0 bb W v) with hx' | hx'
      · have hsplit : (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) =
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x - mx_G ε x') (mx_E2 vs W Wr M v) +
              ((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) -
                (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) := by
          rw [inner_sub_left]; ring
        rw [hsplit]
        have h1 := hT2 hx hx'
        have h2 := hT1 x' (by linarith)
        have hm := mx_g2_fin_aux (Cb * CG) Cd ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v)
          (mx_c Wr v / mx_pw hh A0 bb W v * 1) (mx_c Wr v / mx_pw hh A0 bb W v * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))
          (mx_Tq2 hh A0 bb W Wr ε x x' v) (mul_nonneg hCb0 hCG0) hCd0 hX0 hZ1 hZ2 (hQx hx)
        refine (abs_add_le _ _).trans ?_
        linarith [h1, h2, hm]
      · have hz' := hbz x' hx'
        have e : (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) =
            ((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) -
              (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) * inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) := by
          rw [hz']; ring
        rw [e]
        have h1 := hT1 x (by linarith)
        have hm := mx_g2_fin_aux (Cb * CG) Cd ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) 0
          (mx_c Wr v / mx_pw hh A0 bb W v * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))
          (mx_Tq2 hh A0 bb W Wr ε x x' v) (mul_nonneg hCb0 hCG0) hCd0 hX0 le_rfl hZ2
          (by linarith [hQ2, mul_nonneg hcp hind2])
        linarith [h1, hm]
    · have hz := hbz x hx
      rcases le_or_gt ‖x'‖ (2 * mx_pw hh A0 bb W v) with hx' | hx'
      · have e : (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) =
            ((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) -
              (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) := by
          rw [hz]; ring
        rw [e]
        have h1 := hT1 x' (by linarith)
        have hm := mx_g2_fin_aux (Cb * CG) Cd ((1 + Real.log (1 + 8 * hh / ε)) * κ₀ * mx_Gam vs W M v) 0
          (mx_c Wr v / mx_pw hh A0 bb W v * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))
          (mx_Tq2 hh A0 bb W Wr ε x x' v) (mul_nonneg hCb0 hCG0) hCd0 hX0 le_rfl hZ2
          (by linarith [hQ2, mul_nonneg hcp hind2])
        linarith [h1, hm]
      · have e : (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
            (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) = 0 := by
          rw [hz, hbz x' hx']; ring
        rw [e, abs_zero]
        exact mul_nonneg (mul_nonneg hBC hX0) hQ0
  have hB := neg_abs_le ((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) * inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
      (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x'))) * inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v))
  linarith [key, hB]

theorem mx_ge_b2 (M : ℕ) : ∃ C : ℝ, ∀ (vs W Wr hh A0 bb ε s2 κ₀ φ : ℝ) (x x' v : Pos),
    0 < W → W ≤ 1 → 0 < Wr → Wr ≤ W → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 → 0 ≤ κ₀ → 0 ≤ φ →
    φ * ‖x - x'‖ ^ 2 ≤ κ₀ →
    -(C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * κ₀ * mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then 1 else 0)) *
        mx_Tq2 hh A0 bb W Wr ε x x' v ≤
      fderiv ℝ (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') v (φ • (x - x')) -
        fderiv ℝ (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x' v') v (φ • (x - x')) := by
  obtain ⟨AC, hA⟩ := mx_g2_partA M
  obtain ⟨BC, hB⟩ := mx_g2_partB M
  obtain ⟨Kp, hKp0, hKp⟩ := mx_g2_psi_d M
  obtain ⟨Cd, hCd0, hCd⟩ := mx_g2_bdiff
  obtain ⟨Com, hCom0, hCom⟩ := mx_om_diff_le
  refine ⟨AC + BC + 2 * (Cd + Com * Kp), fun vs W Wr hh A0 bb ε s2 κ₀ φ x x' v hW hW1 hWr hWWr hvs hA0 hb hh0 hε hs2 hκ hφ hκ2 => ?_⟩
  by_cases hv : ‖v‖ ≤ 2 * W
  · rw [if_pos hv, mul_one]
    rw [mx_g2_fderiv_v vs W Wr M hh A0 bb ε s2 hW hWr hW1 hvs hA0 hb hh0 hε x v (φ • (x - x')),
      mx_g2_fderiv_v vs W Wr M hh A0 bb ε s2 hW hWr hW1 hvs hA0 hb hh0 hε x' v (φ • (x - x'))]
    have hpA := hA vs W Wr hh A0 bb ε κ₀ φ x x' v hW hW1 hWr hWWr hv hvs hA0 hb hh0 hε hκ hφ hκ2
    have hpB := hB vs W Wr hh A0 bb ε κ₀ φ x x' v hW hW1 hWr hWWr hvs hA0 hb hh0 hε hκ hφ hκ2
    have hK : ‖φ • (x - x')‖ = φ * ‖x - x'‖ := by rw [norm_smul, Real.norm_of_nonneg hφ]
    have hcr : 0 < mx_c Wr v := by unfold mx_c; positivity
    have hsn : 0 ≤ √(mx_c Wr v) := Real.sqrt_nonneg _
    have hsq : √(mx_c Wr v) * √(mx_c Wr v) = mx_c Wr v := Real.mul_self_sqrt hcr.le
    have hΓ : 0 ≤ mx_Gam vs W M v := (mx_Gam_pos hW hvs M v).le
    have hp : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA0 hb hW v
    have hcp : 0 ≤ mx_c Wr v / mx_pw hh A0 bb W v := div_nonneg hcr.le hp.le
    have hIp0 : 0 ≤ (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
      intervalIntegral.integral_nonneg zero_le_one (fun s _ => by split_ifs <;> norm_num)
    have hIp : 0 ≤ (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) / mx_pw hh A0 bb W v :=
      div_nonneg hIp0 hp.le
    have hK2 : ‖x - x'‖ * (φ * ‖x - x'‖) ≤ κ₀ := by
      have e : ‖x - x'‖ * (φ * ‖x - x'‖) = φ * ‖x - x'‖ ^ 2 := by ring
      linarith
    have hind2 : (0:ℝ) ≤ (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by split_ifs <;> norm_num
    have hind1 : (0:ℝ) ≤ (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) := by split_ifs <;> norm_num
    have hP1 : 0 ≤ ‖v‖ ^ 2 * mx_c Wr v ^ 2 / (ε + ‖x‖) :=
      div_nonneg (by positivity) (by positivity)
    have hZ2Tq : mx_c Wr v / mx_pw hh A0 bb W v * (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) ≤
        mx_Tq2 hh A0 bb W Wr ε x x' v := by
      have hT : mx_Tq2 hh A0 bb W Wr ε x x' v =
          ‖v‖ ^ 2 * mx_c Wr v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) +
            mx_c Wr v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) +
            mx_c Wr v / mx_pw hh A0 bb W v *
              (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := rfl
      rw [hT]
      have := mul_nonneg hP1 hind1
      have := mul_nonneg hcp hind2
      linarith
    have hgv : |mx_chi W v * mx_Gam vs W M v| ≤ mx_Gam vs W M v := by
      have hχ0 : 0 ≤ mx_chi W v := mx_h_nonneg _
      have hχ1 : mx_chi W v ≤ 1 := mx_h_le_one _
      rw [abs_of_nonneg (mul_nonneg hχ0 hΓ)]
      exact mul_le_of_le_one_left hΓ hχ1
    have hb1 := hCd hh A0 bb W Wr x x' v (φ • (x - x')) hW hW1 hA0 hb hh0 hWr hWWr
    rw [hK] at hb1
    have hom1 := hCom hh A0 bb W x x' v hW hW1 hA0 hb hh0
    have hψK := hKp vs W Wr v (φ • (x - x')) hW hWr hWWr hvs hv
    rw [hK, Real.norm_eq_abs] at hψK
    have hY1 : |((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) -
        (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) *
          (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v))| ≤
        Cd * (κ₀ * mx_Gam vs W M v * (mx_c Wr v / mx_pw hh A0 bb W v *
          (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))) := by
      rw [abs_mul]
      have hψb' : |√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)| ≤ mx_Gam vs W M v * √(mx_c Wr v) := by
        rw [abs_mul, abs_of_nonneg hsn]
        calc √(mx_c Wr v) * |mx_chi W v * mx_Gam vs W M v| ≤ √(mx_c Wr v) * mx_Gam vs W M v :=
              mul_le_mul_of_nonneg_left hgv hsn
          _ = mx_Gam vs W M v * √(mx_c Wr v) := mul_comm _ _
      have hnn : 0 ≤ Cd * ‖x - x'‖ * √(mx_c Wr v) * (φ * ‖x - x'‖) / mx_pw hh A0 bb W v *
          (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
        mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd0 (norm_nonneg _)) hsn)
          (mul_nonneg hφ (norm_nonneg _))) hp.le) hIp0
      calc _ ≤ _ := mul_le_mul hb1 hψb' (abs_nonneg _) hnn
        _ = Cd * (mx_Gam vs W M v * (√(mx_c Wr v) * √(mx_c Wr v))) * (‖x - x'‖ * (φ * ‖x - x'‖)) *
              ((∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) / mx_pw hh A0 bb W v) := by ring
        _ = Cd * (mx_Gam vs W M v * mx_c Wr v) * (‖x - x'‖ * (φ * ‖x - x'‖)) *
              ((∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) / mx_pw hh A0 bb W v) := by rw [hsq]
        _ ≤ Cd * (mx_Gam vs W M v * mx_c Wr v) * κ₀ *
              ((∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) / mx_pw hh A0 bb W v) := by
          apply mul_le_mul_of_nonneg_right _ hIp
          exact mul_le_mul_of_nonneg_left hK2 (mul_nonneg hCd0 (mul_nonneg hΓ hcr.le))
        _ = _ := by ring
    have hψK' : |fderiv ℝ (fun v' => √(mx_c Wr v') * (mx_chi W v' * mx_Gam vs W M v')) v (φ • (x - x'))| ≤
        Kp * mx_Gam vs W M v * mx_c Wr v * (φ * ‖x - x'‖) := hψK
    have hY2 : |(mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v) *
        fderiv ℝ (fun v' => √(mx_c Wr v') * (mx_chi W v' * mx_Gam vs W M v')) v (φ • (x - x'))| ≤
        Com * Kp * (κ₀ * mx_Gam vs W M v * (mx_c Wr v / mx_pw hh A0 bb W v *
          (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))) := by
      rw [abs_mul]
      have hnn1 : 0 ≤ Com * ‖x - x'‖ / mx_pw hh A0 bb W v *
          (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
        mul_nonneg (div_nonneg (mul_nonneg hCom0 (norm_nonneg _)) hp.le) hIp0
      calc _ ≤ _ := mul_le_mul hom1 hψK' (abs_nonneg _) hnn1
        _ = Com * Kp * (mx_Gam vs W M v * mx_c Wr v * (‖x - x'‖ * (φ * ‖x - x'‖))) *
              ((∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) / mx_pw hh A0 bb W v) := by ring
        _ ≤ Com * Kp * (mx_Gam vs W M v * mx_c Wr v * κ₀) *
              ((∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) / mx_pw hh A0 bb W v) := by
          apply mul_le_mul_of_nonneg_right _ hIp
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK2 (mul_nonneg hΓ hcr.le)) (mul_nonneg hCom0 hKp0)
        _ = _ := by ring
    have hY : |((fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v (φ • (x - x'))) -
        (fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v (φ • (x - x')))) *
          (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)) +
        (mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v) *
          fderiv ℝ (fun v' => √(mx_c Wr v') * (mx_chi W v' * mx_Gam vs W M v')) v (φ • (x - x'))| ≤
        (Cd + Com * Kp) * (κ₀ * mx_Gam vs W M v) * mx_Tq2 hh A0 bb W Wr ε x x' v := by
      have hnn : 0 ≤ (Cd + Com * Kp) * (κ₀ * mx_Gam vs W M v) :=
        mul_nonneg (add_nonneg hCd0 (mul_nonneg hCom0 hKp0)) (mul_nonneg hκ hΓ)
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ Cd * (κ₀ * mx_Gam vs W M v * (mx_c Wr v / mx_pw hh A0 bb W v *
              (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))) +
            Com * Kp * (κ₀ * mx_Gam vs W M v * (mx_c Wr v / mx_pw hh A0 bb W v *
              (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)))) :=
          add_le_add hY1 hY2
        _ = (Cd + Com * Kp) * (κ₀ * mx_Gam vs W M v) * (mx_c Wr v / mx_pw hh A0 bb W v *
              (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0))) := by ring
        _ ≤ (Cd + Com * Kp) * (κ₀ * mx_Gam vs W M v) * mx_Tq2 hh A0 bb W Wr ε x x' v :=
          mul_le_mul_of_nonneg_left hZ2Tq hnn
    have h4 := mul_le_mul_of_nonneg_left hpA hs2
    have h5 := mul_le_mul_of_nonneg_left hpB hs2
    have hLg' : 0 ≤ 2 * (1 + Real.log (1 + 8 * hh / ε)) := by
      linarith [mx_log_nonneg hε (ρ := 8 * hh) (by positivity)]
    have h7 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hY) hLg'
    have h8 := mul_le_mul_of_nonneg_left h7 hs2
    linarith [h4, h5, h8]
  · have hv' : 2 * W < ‖v‖ := lt_of_not_ge hv
    have hz : ∀ y : Pos, fderiv ℝ (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 y v') v (φ • (x - x')) = 0 := by
      intro y
      have hev : (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 y v') =ᶠ[𝓝 v] fun _ => (0:ℝ) := by
        filter_upwards [mx_chi_zero_near hW hv'] with v' hv''
        simp [mx_ge, mx_E2, hv'']
      rw [hev.fderiv_eq]
      simp
    rw [hz x, hz x', if_neg hv]
    simp

end ChaosF.Proofs
