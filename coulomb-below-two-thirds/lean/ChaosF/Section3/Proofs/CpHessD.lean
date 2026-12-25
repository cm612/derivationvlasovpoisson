module

public import ChaosF.Section3.Proofs.CpHessE

/-! # Part F, Section 3: the P2 piece of the velocity-Hessian estimate (FILE CpHessD, prefix `cp_`)

Pointwise bound of `DG(y)(v - D)`, `y = x - X`, `D = Xd`, using `mx_DG_upper_aux`. Either the
velocity lies within `L² w` of `w • pt.2` (then `‖v - D‖ ≤ 10 U`), or the box has
`L² ≤ ‖p - pt e‖` and `‖v - D‖ ≤ U (‖p - pt e‖ + 9)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma cp_d3_pt {ε U w L R2 Λ Y : ℝ} (hε : 0 < ε) (hw : 0 < w) (hwU : w ≤ U) (hU : 0 < U)
    (hΛ : 1 + Real.log (1 + R2 / ε) ≤ Λ) (hL : L ^ 2 * w ≤ U / 16) (hY0 : 0 ≤ Y)
    (y D vel V W : Pos) (hy : ‖y‖ ≤ R2) (hDV : ‖D - V‖ ≤ U) (hWV : ‖W - V‖ ≤ 8 * U)
    (hvW : ‖vel - W‖ ≤ w * Y) :
    ‖fderiv ℝ (mx_G ε) y (vel - D)‖ ≤
      40 * Λ * U / (ε + ‖y‖) + (if L ^ 2 ≤ Y then 4 * Λ * (U * (Y + 9)) / ε else 0) := by
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hR2 : 0 ≤ R2 := le_trans hy0 hy
  have hpos : 0 < ε + ‖y‖ := by linarith
  have hlog0 : 0 ≤ Real.log (1 + R2 / ε) :=
    Real.log_nonneg (by have := div_nonneg hR2 hε.le; linarith)
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hlog : Real.log (1 + ‖y‖ / ε) ≤ Real.log (1 + R2 / ε) :=
    Real.log_le_log (by have := div_nonneg hy0 hε.le; linarith)
      (by have := div_le_div_of_nonneg_right hy hε.le; linarith)
  have hg : ‖fderiv ℝ (mx_G ε) y‖ ≤ 4 * Λ / (ε + ‖y‖) := by
    have h1 := mx_DG_upper_aux hε y
    have h2 : 4 * (1 + Real.log (1 + ‖y‖ / ε)) ≤ 4 * Λ := by linarith
    exact le_trans h1 (div_le_div_of_nonneg_right h2 hpos.le)
  have hop : ‖fderiv ℝ (mx_G ε) y (vel - D)‖ ≤ ‖fderiv ℝ (mx_G ε) y‖ * ‖vel - D‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hsplit : vel - D = (vel - W) + (W - V) + (V - D) := by abel
  have hnorm : ‖vel - D‖ = ‖(vel - W) + (W - V) + (V - D)‖ := congrArg norm hsplit
  have h1 := norm_add_le ((vel - W) + (W - V)) (V - D)
  have h2 := norm_add_le (vel - W) (W - V)
  have hVD : ‖V - D‖ = ‖D - V‖ := norm_sub_rev V D
  have htri : ‖vel - D‖ ≤ ‖vel - W‖ + 9 * U := by linarith
  have hite0 : 0 ≤ (if L ^ 2 ≤ Y then 4 * Λ * (U * (Y + 9)) / ε else 0) := by
    split_ifs
    · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ0) (mul_nonneg hU.le (by linarith)))
        hε.le
    · exact le_refl _
  have hfirst0 : 0 ≤ 40 * Λ * U / (ε + ‖y‖) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ0) hU.le) hpos.le
  by_cases hc : ‖vel - W‖ ≤ L ^ 2 * w
  · have hA : ‖vel - D‖ ≤ 10 * U := by linarith
    have hsmall : ‖fderiv ℝ (mx_G ε) y (vel - D)‖ ≤ 40 * Λ * U / (ε + ‖y‖) := by
      calc _ ≤ ‖fderiv ℝ (mx_G ε) y‖ * ‖vel - D‖ := hop
        _ ≤ 4 * Λ / (ε + ‖y‖) * (10 * U) :=
          mul_le_mul hg hA (norm_nonneg _) (div_nonneg (by linarith) hpos.le)
        _ = 40 * Λ * U / (ε + ‖y‖) := by ring
    linarith
  · have hLY : L ^ 2 ≤ Y := by
      have h3 : L ^ 2 * w < Y * w := by
        have := not_le.1 hc
        nlinarith
      exact (lt_of_mul_lt_mul_right h3 hw.le).le
    rw [if_pos hLY]
    have hWY : ‖vel - W‖ ≤ U * Y := le_trans hvW (by nlinarith)
    have hD : ‖vel - D‖ ≤ U * (Y + 9) := by nlinarith
    have hg' : 4 * Λ / (ε + ‖y‖) ≤ 4 * Λ / ε :=
      div_le_div_of_nonneg_left (by linarith) hε (by linarith)
    have hfin : ‖fderiv ℝ (mx_G ε) y (vel - D)‖ ≤ 4 * Λ * (U * (Y + 9)) / ε := by
      calc _ ≤ ‖fderiv ℝ (mx_G ε) y‖ * ‖vel - D‖ := hop
        _ ≤ 4 * Λ / ε * (U * (Y + 9)) :=
          mul_le_mul (le_trans hg hg') hD (norm_nonneg _) (div_nonneg (by linarith) hε.le)
        _ = 4 * Λ * (U * (Y + 9)) / ε := by ring
    linarith

/-- The P2 bound for one box, with the weight `mx_be (p - mx_pt e)` of the phase point `p`. -/
lemma cp_d3_box {ε U w L R2 Λ : ℝ} (hε : 0 < ε) (hw : 0 < w) (hwU : w ≤ U) (hU : 0 < U)
    (hΛ : 1 + Real.log (1 + R2 / ε) ≤ Λ) (hL : L ^ 2 * w ≤ U / 16) (p : Phase) (e : cp_Lat)
    (x X D V v : Pos) (hp : p.2 = w⁻¹ • v) (hy : ‖x - X‖ ≤ R2) (hDV : ‖D - V‖ ≤ U)
    (hWV : ‖w • (mx_pt e).2 - V‖ ≤ 8 * U) :
    ‖fderiv ℝ (mx_G ε) (x - X) (v - D)‖ * mx_be (p - mx_pt e) / (U * w ^ 2) ≤
      40 * Λ * mx_be (p - mx_pt e) / ((ε + ‖x - X‖) * w ^ 2) +
        (if L ^ 2 ≤ ‖p - mx_pt e‖ then
          4 * Λ / (ε * w ^ 2) * ((‖p - mx_pt e‖ + 9) * mx_be (p - mx_pt e)) else 0) := by
  have hY0 : 0 ≤ ‖p - mx_pt e‖ := norm_nonneg _
  have hvW : ‖v - w • (mx_pt e).2‖ ≤ w * ‖p - mx_pt e‖ := by
    have e1 : v - w • (mx_pt e).2 = w • ((p - mx_pt e).2) := by
      rw [Prod.snd_sub, hp, smul_sub, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
    rw [e1, norm_smul, Real.norm_of_nonneg hw.le]
    exact mul_le_mul_of_nonneg_left (norm_snd_le _) hw.le
  have hP := cp_d3_pt hε hw hwU hU hΛ hL hY0 (x - X) D v V (w • (mx_pt e).2) hy hDV
    hWV hvW
  have hbe0 : 0 ≤ mx_be (p - mx_pt e) := (mx_be_pos _).le
  have hUw : 0 < U * w ^ 2 := mul_pos hU (pow_pos hw 2)
  have hεy : ε + ‖x - X‖ ≠ 0 := ne_of_gt (by linarith [norm_nonneg (x - X)])
  have key : (40 * Λ * U / (ε + ‖x - X‖) + (if L ^ 2 ≤ ‖p - mx_pt e‖ then
        4 * Λ * (U * (‖p - mx_pt e‖ + 9)) / ε else 0)) * mx_be (p - mx_pt e) / (U * w ^ 2)
      = 40 * Λ * mx_be (p - mx_pt e) / ((ε + ‖x - X‖) * w ^ 2) +
        (if L ^ 2 ≤ ‖p - mx_pt e‖ then
          4 * Λ / (ε * w ^ 2) * ((‖p - mx_pt e‖ + 9) * mx_be (p - mx_pt e)) else 0) := by
    split_ifs <;> (field_simp; try ring)
  calc _ ≤ (40 * Λ * U / (ε + ‖x - X‖) + (if L ^ 2 ≤ ‖p - mx_pt e‖ then
        4 * Λ * (U * (‖p - mx_pt e‖ + 9)) / ε else 0)) * mx_be (p - mx_pt e) / (U * w ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP hbe0) hUw.le
    _ = _ := key

/-- The P2 bound summed over the boxes of one slab, with the tail `C exp(-L²/8)`. -/
lemma cp_d3_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w L R2 Λ : ℝ) (p : Phase) (𝒞 : Finset cp_Lat)
    (x v : Pos) (X D V : cp_Lat → Pos), 0 < ε → 0 < w → w ≤ U → 0 < U →
    1 + Real.log (1 + R2 / ε) ≤ Λ → 0 ≤ R2 → L ^ 2 * w ≤ U / 16 → p.2 = w⁻¹ • v →
    (∀ e ∈ 𝒞, ‖x - X e‖ ≤ R2) → (∀ e ∈ 𝒞, ‖D e - V e‖ ≤ U) →
    (∀ e ∈ 𝒞, ‖w • (mx_pt e).2 - V e‖ ≤ 8 * U) →
    ∑ e ∈ 𝒞, ‖fderiv ℝ (mx_G ε) (x - X e) (v - D e)‖ * mx_be (p - mx_pt e) / (U * w ^ 2)
      ≤ 40 * Λ * ∑ e ∈ 𝒞, mx_be (p - mx_pt e) / ((ε + ‖x - X e‖) * w ^ 2)
        + 4 * Λ / (ε * w ^ 2) * (C * Real.exp (-L ^ 2 / 8)) := by
  obtain ⟨C, hC0, hC⟩ := cp_tail
  refine ⟨C, hC0, fun ε U w L R2 Λ p 𝒞 x v X D V hε hw hwU hU hΛ hR2 hL hp hy hDV hWV => ?_⟩
  have hsum := Finset.sum_le_sum fun e he =>
    cp_d3_box hε hw hwU hU hΛ hL p e x (X e) (D e) (V e) v hp (hy e he) (hDV e he) (hWV e he)
  have hsplit : ∑ e ∈ 𝒞, (40 * Λ * mx_be (p - mx_pt e) / ((ε + ‖x - X e‖) * w ^ 2) +
        (if L ^ 2 ≤ ‖p - mx_pt e‖ then
          4 * Λ / (ε * w ^ 2) * ((‖p - mx_pt e‖ + 9) * mx_be (p - mx_pt e)) else 0))
      = 40 * Λ * ∑ e ∈ 𝒞, mx_be (p - mx_pt e) / ((ε + ‖x - X e‖) * w ^ 2)
        + 4 * Λ / (ε * w ^ 2) * ∑ e ∈ 𝒞.filter (fun e => L ^ 2 ≤ ‖p - mx_pt e‖),
            (‖p - mx_pt e‖ + 9) * mx_be (p - mx_pt e) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    congr 1
    all_goals first
      | exact Finset.sum_congr rfl fun e _ => by ring
      | exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  have htail := hC p 𝒞 (L ^ 2) (sq_nonneg L)
  have hΛ0 : 0 ≤ Λ := by
    have h0 : 0 ≤ R2 / ε := div_nonneg hR2 hε.le
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + R2 / ε)
    linarith
  have hk : 0 ≤ 4 * Λ / (ε * w ^ 2) :=
    div_nonneg (mul_nonneg (by norm_num) hΛ0) (mul_nonneg hε.le (sq_nonneg w))
  rw [hsplit] at hsum
  have h2 := mul_le_mul_of_nonneg_left htail hk
  linarith

end ChaosF.Proofs
