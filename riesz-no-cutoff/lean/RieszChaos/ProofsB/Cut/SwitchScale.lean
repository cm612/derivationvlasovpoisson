module

public import RieszChaos.ProofsB.Cut.SwitchDyadic

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped Topology

/-- On the velocity cutoff the switch support is eventually inside the
short spatial range, and its dyadic count costs only an arbitrary power. -/
theorem cut_switch_scale (row : ScalesRow) (hrow : IsSignScaleRow row) {η : ℝ}
    (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧
      ∀ W : Pos, ‖W‖ ≤ 2 * (N : ℝ) ^ min η (1 / 20) →
        let B := predictionRadius row N (signB row N) W
        let L := 3 * B + 3 * signm row N * ‖W‖
        L ≤ 1 / 2 ∧ 2 + Real.logb 2 (L / B) ≤ D * (N : ℝ) ^ η := by
  let ε := min η (1 / 20)
  have hε : 0 < ε := lt_min hη (by norm_num)
  have hεm : ε + 1 / 10 ≤ (row.m : ℝ) := by
    have hε' : ε ≤ 1 / 20 := min_le_right _ _
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb] <;> linarith
  have hb1 : (row.b : ℝ) ≤ 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hsmall₀ : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ N : ℕ in atTop, 9 * (N : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 / 2 := by
    have ht := hsmall₀.const_mul 9
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
    exact hN.le
  have hlog : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ η := by
    have ht : (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x ^ η :=
      isLittleO_log_rpow_atTop hη
    have hreal : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ η := by
      filter_upwards [ht.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) η)] using hx
    exact tendsto_natCast_atTop_atTop.eventually hreal
  refine ⟨2 + (Real.log 2)⁻¹, by positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)], ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall, hlog] with N hN hNsmall hNlog
  refine ⟨hN, ?_⟩
  intro W hW B L
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hm : 0 < signm row N := swi_m_pos row hN
  have hb : 0 < signB row N := swi_signB_pos row hN
  have hB : 0 < B := predictionRadius_pos row hN hb W
  have hBL : B ≤ L := by dsimp [L]; nlinarith [mul_nonneg hm.le (norm_nonneg W)]
  have hBm : B ≤ signm row N := predictionRadius_le_signm hrow hN W
  have hNε : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 hε.le
  have hL : L ≤ 1 / 2 := by
    calc
      L ≤ 3 * signm row N * (1 + 2 * (N : ℝ) ^ ε) := by
        dsimp only [L]
        have hmul := mul_le_mul_of_nonneg_left hW (show 0 ≤ 3 * signm row N by positivity)
        linarith
      _ ≤ 9 * (signm row N * (N : ℝ) ^ ε) := by
        nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hNε)]
      _ ≤ 9 * (N : ℝ) ^ (-(1 / 10 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [signm, lengthScale, ← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ _ := hNsmall
  refine ⟨hL, ?_⟩
  have hθ := swi_theta_le_one row hrow hN
  have hbB : signB row N ≤ B := swi_radius_ge row hN hb hθ (swi_predictionP_nonneg row hrow) W
  have hBN : (N : ℝ)⁻¹ ≤ B := by
    apply le_trans _ hbB
    rw [signB, lengthScale, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hratio : L / B ≤ N := by
    have hc := mul_le_mul_of_nonneg_right hBN hNpos.le
    rw [inv_mul_cancel₀ hNpos.ne'] at hc
    exact (div_le_iff₀ hB).mpr (by linarith)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (div_pos (hB.trans_le hBL) hB) hratio
  have hNη : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη.le
  calc
    _ ≤ 2 + Real.logb 2 (N : ℝ) := add_le_add_right hlog' _
    _ ≤ 2 + (N : ℝ) ^ η / Real.log 2 :=
      add_le_add_right (div_le_div_of_nonneg_right hNlog hlog₂.le) _
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      nlinarith

end RieszChaos.ProofsB
