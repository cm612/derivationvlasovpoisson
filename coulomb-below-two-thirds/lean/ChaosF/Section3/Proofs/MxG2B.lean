module

public import ChaosF.Section3.Proofs.MxG2A

/-! # Part F, Section 3: the additional test, part B (FILE MxG2B, prefix `mx_`)

The sum of the two tests of the additional source, `c Γ + F2 ≥ c₁ c_{Wr} Γ` on `‖v‖ ≤ 2W`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_c_le_two_mul {W Wr : ℝ} (hWr : 0 < Wr) (hWWr : Wr ≤ W) (v : Pos) (hv : W ≤ ‖v‖) :
    mx_c Wr v ≤ 2 * mx_c W v := by
  unfold mx_c
  have h1 : 0 < Wr ^ 2 + ‖v‖ ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hWr 2) (sq_nonneg _)
  have hWpos : 0 < W := lt_of_lt_of_le hWr hWWr
  have h2 : 0 < W ^ 2 + ‖v‖ ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hWpos 2) (sq_nonneg _)
  have hv2 : W ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [← sub_nonneg]
  have e : 2 * (W ^ 2 + ‖v‖ ^ 2)⁻¹ - (Wr ^ 2 + ‖v‖ ^ 2)⁻¹ =
      (2 * (Wr ^ 2 + ‖v‖ ^ 2) - (W ^ 2 + ‖v‖ ^ 2)) / ((W ^ 2 + ‖v‖ ^ 2) * (Wr ^ 2 + ‖v‖ ^ 2)) := by
    field_simp
  rw [e]
  apply div_nonneg
  · nlinarith [sq_nonneg Wr]
  · positivity

theorem mx_sum_lower : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (vs W Wr : ℝ) (M : ℕ) (v : Pos), 0 < W → 0 < Wr →
    Wr ≤ W → 0 ≤ vs → ‖v‖ ≤ 2 * W →
    c₁ * mx_c Wr v * mx_Gam vs W M v ≤ mx_c W v * mx_Gam vs W M v + mx_Fe vs W Wr M v := by
  refine ⟨1 / 2, by norm_num, fun vs W Wr M v hW hWr hWWr hvs hv => ?_⟩
  have hΓ0 : 0 ≤ mx_Gam vs W M v := (mx_Gam_pos hW hvs M v).le
  have hcr0 : 0 ≤ mx_c Wr v := by unfold mx_c; positivity
  have hF2 : 0 ≤ mx_Fe vs W Wr M v := mx_Fe_nonneg vs W Wr M v hW hWr hWWr hvs
  by_cases hW' : ‖v‖ ≤ W
  · have hχ : mx_chi W v = 1 := by
      unfold mx_chi
      apply mx_h_one
      rw [div_le_one (by positivity)]
      nlinarith [norm_nonneg v]
    have hsum : mx_c W v * mx_Gam vs W M v + mx_Fe vs W Wr M v = mx_c Wr v * mx_Gam vs W M v := by
      unfold mx_Fe
      rw [hχ]
      ring
    rw [hsum]
    nlinarith [mul_nonneg hcr0 hΓ0]
  · have hv' : W ≤ ‖v‖ := (not_le.1 hW').le
    have hk : mx_c Wr v ≤ 2 * mx_c W v := mx_c_le_two_mul hWr hWWr v hv'
    have hk' : mx_c Wr v * mx_Gam vs W M v ≤ 2 * mx_c W v * mx_Gam vs W M v :=
      mul_le_mul_of_nonneg_right hk hΓ0
    nlinarith [hF2, hk']


lemma mx_Fe_norm_le (vs W Wr : ℝ) (M : ℕ) (v : Pos) (hW : 0 < W) (hWr : 0 < Wr) (hWWr : Wr ≤ W)
    (hvs : 0 ≤ vs) : mx_Fe vs W Wr M v * ‖v‖ ≤ mx_Gam vs W M v * √(mx_c Wr v) := by
  have hΓ0 : 0 ≤ mx_Gam vs W M v := (mx_Gam_pos hW hvs M v).le
  have hcc : mx_c W v ≤ mx_c Wr v := by
    unfold mx_c
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hcW : 0 ≤ mx_c W v := by unfold mx_c; positivity
  have hcr0 : 0 < mx_c Wr v := by unfold mx_c; positivity
  have hsq : √(mx_c Wr v) ^ 2 = mx_c Wr v := Real.sq_sqrt hcr0.le
  have h1 : √(mx_c Wr v) * ‖v‖ ≤ 1 := by
    have hcv := mx_c_mul_sq_le hWr v
    nlinarith [Real.sqrt_nonneg (mx_c Wr v), norm_nonneg v, mul_nonneg (Real.sqrt_nonneg (mx_c Wr v)) (norm_nonneg v)]
  have hFle : mx_Fe vs W Wr M v ≤ mx_Gam vs W M v * mx_c Wr v := by
    unfold mx_Fe
    have hχ : mx_chi W v * mx_Gam vs W M v ≤ mx_Gam vs W M v :=
      mul_le_of_le_one_left hΓ0 (mx_h_le_one _)
    calc mx_chi W v * mx_Gam vs W M v * (mx_c Wr v - mx_c W v)
        ≤ mx_Gam vs W M v * (mx_c Wr v - mx_c W v) :=
          mul_le_mul_of_nonneg_right hχ (by linarith)
      _ ≤ mx_Gam vs W M v * mx_c Wr v :=
          mul_le_mul_of_nonneg_left (by linarith) hΓ0
  have hF0 : 0 ≤ mx_Fe vs W Wr M v := mx_Fe_nonneg vs W Wr M v hW hWr hWWr hvs
  calc mx_Fe vs W Wr M v * ‖v‖ ≤ mx_Gam vs W M v * mx_c Wr v * ‖v‖ :=
        mul_le_mul_of_nonneg_right hFle (norm_nonneg _)
    _ = mx_Gam vs W M v * √(mx_c Wr v) ^ 2 * ‖v‖ := by rw [hsq]
    _ = mx_Gam vs W M v * √(mx_c Wr v) * (√(mx_c Wr v) * ‖v‖) := by ring
    _ ≤ mx_Gam vs W M v * √(mx_c Wr v) * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hΓ0 (Real.sqrt_nonneg _))
    _ = _ := mul_one _

lemma mx_ge_fderiv_x (vs W Wr : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (hε : 0 < ε) (x v y : Pos) :
    fderiv ℝ (fun x' => mx_ge vs W Wr M hh A0 bb ε s2 x' v) x y =
      s2 * (fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x y *
          (inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
            2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v))) +
        mx_om hh A0 bb W x v * inner ℝ (mx_E2 vs W Wr M v) (fderiv ℝ (mx_G ε) x y)) := by
  have hOm : ContDiff ℝ (⊤ : ℕ∞) (fun x' : Pos => mx_om hh A0 bb W x' v) :=
    mx_h_contDiff.comp ((contDiff_norm_sq ℝ).mul contDiff_const)
  have hO : HasFDerivAt (fun x' => mx_om hh A0 bb W x' v)
      (fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x) x :=
    ((hOm.differentiable (by simp)) x).hasFDerivAt
  have hG : HasFDerivAt (mx_G ε) (fderiv ℝ (mx_G ε) x) x :=
    (mx_G_differentiableAt hε x).hasFDerivAt
  have hI : HasFDerivAt (fun x' => inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v))
      ((innerSL ℝ (mx_E2 vs W Wr M v)).comp (fderiv ℝ (mx_G ε) x)) x := by
    have h := (innerSL ℝ (mx_E2 vs W Wr M v)).hasFDerivAt.comp x hG
    convert h using 1
    funext x'
    simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  have hfun : (fun x' => mx_ge vs W Wr M hh A0 bb ε s2 x' v) =
      fun x' => s2 * (mx_om hh A0 bb W x' v * (inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) -
        2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)))) := by
    funext x'
    unfold mx_ge
    ring
  have hP : HasFDerivAt (fun x' => s2 * (mx_om hh A0 bb W x' v * (inner ℝ (mx_G ε x') (mx_E2 vs W Wr M v) -
        2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)))))
      (s2 • (mx_om hh A0 bb W x v • ((innerSL ℝ (mx_E2 vs W Wr M v)).comp (fderiv ℝ (mx_G ε) x)) +
        (inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
          2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v))) •
          fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x)) x :=
    (hO.mul (hI.sub_const _)).const_mul s2
  rw [hfun, hP.fderiv]
  simp [innerSL_apply_apply, smul_eq_mul]
  ring


theorem mx_ge_b3 : ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ (M : ℕ) (vs W Wr hh A0 bb ε s2 : ℝ) (x v e : Pos),
    0 < W → W ≤ 1 → 0 < Wr → Wr ≤ W → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    C * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ ≤ ‖v‖ →
    c₁ * s2 * mx_Fe vs W Wr M v * ‖v‖ ^ 2 / (ε + ‖x‖) *
        (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) -
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * ‖v‖ * √(mx_c Wr v) /
        mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then 1 else 0) ≤
      fderiv ℝ (fun x' => mx_ge vs W Wr M hh A0 bb ε s2 x' v) x (v - e) := by
  obtain ⟨c₀, hc₀, hDG⟩ := mx_DG_lower
  obtain ⟨CG0, hCG0⟩ := mx_DG_upper
  obtain ⟨Com0, hCom0⟩ := mx_om_dx_bound
  obtain ⟨C, hC1, hC2, hC3⟩ : ∃ C : ℝ, 1 ≤ C ∧ 4 * |CG0| ≤ C * c₀ ∧ 6 * |Com0| ≤ C := by
    have hm : 4 * |CG0| / c₀ ≤ max (max 1 (4 * |CG0| / c₀)) (6 * |Com0|) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨max (max 1 (4 * |CG0| / c₀)) (6 * |Com0|),
      le_trans (le_max_left _ _) (le_max_left _ _), ?_, le_max_right _ _⟩
    exact (div_le_iff₀ hc₀).1 hm
  refine ⟨c₀ / 2, C, by positivity, fun M vs W Wr hh A0 bb ε s2 x v e hW hW1 hWr hWWr hvs hA hb hh0
    hε hs2 hCe => ?_⟩
  by_cases hv2 : 2 * W < ‖v‖
  · have hc0 : mx_chi W v = 0 := by
      unfold mx_chi
      apply mx_h_zero
      rw [le_div_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have hF0 : mx_Fe vs W Wr M v = 0 := by unfold mx_Fe; rw [hc0]; ring
    have hfz : (fun x' => mx_ge vs W Wr M hh A0 bb ε s2 x' v) = fun _ => (0 : ℝ) := by
      funext x'
      simp [mx_ge, mx_E2, hc0]
    have hnv : ¬ ‖v‖ ≤ 2 * W := not_le.2 hv2
    rw [hfz, hF0]
    simp [hnv]
  have hv : ‖v‖ ≤ 2 * W := not_lt.1 hv2
  have hΓ0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hcr0 : 0 < mx_c Wr v := by unfold mx_c; positivity
  have hF0 : 0 ≤ mx_Fe vs W Wr M v := mx_Fe_nonneg vs W Wr M v hW hWr hWWr hvs
  have hpw : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hpwle : mx_pw hh A0 bb W v ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
  have hL1 : 1 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    linarith [mx_log_nonneg hε (ρ := 8 * hh) (by positivity)]
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by linarith
  have hεx : 0 < ε + ‖x‖ := by positivity
  have hne : ‖e‖ ≤ ‖v‖ := by
    have h1 : (1 : ℝ) ≤ C * (1 + Real.log (1 + 8 * hh / ε)) := by nlinarith
    nlinarith [norm_nonneg e]
  have hy : ‖v - e‖ ≤ 2 * ‖v‖ := by linarith [norm_sub_le v e]
  have hE2 : mx_E2 vs W Wr M v = mx_Fe vs W Wr M v • v := mx_E2_eq_smul vs W Wr M v
  have hEn : ‖mx_E2 vs W Wr M v‖ ≤ mx_Gam vs W M v * √(mx_c Wr v) := by
    rw [hE2, norm_smul, Real.norm_of_nonneg hF0]
    exact mx_Fe_norm_le vs W Wr M v hW hWr hWWr hvs
  have hχ01 : 0 ≤ mx_chi W v ∧ mx_chi W v ≤ 1 := ⟨mx_h_nonneg _, mx_h_le_one _⟩
  have hsr : 0 ≤ √(mx_c Wr v) := Real.sqrt_nonneg _
  have hχΓ : mx_chi W v * mx_Gam vs W M v ≤ mx_Gam vs W M v :=
    mul_le_of_le_one_left hΓ0.le hχ01.2
  have hψ0 : 0 ≤ 2 * (1 + Real.log (1 + 8 * hh / ε)) *
      (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)) :=
    mul_nonneg (by linarith) (mul_nonneg hsr (mul_nonneg hχ01.1 hΓ0.le))
  have hψ1 : 2 * (1 + Real.log (1 + 8 * hh / ε)) *
      (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)) ≤
      2 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v))) := by
    calc _ ≤ 2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * mx_Gam vs W M v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hχΓ hsr) (by linarith)
      _ = _ := by ring
  have hR0' : 0 ≤ s2 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v))) :=
    mul_nonneg hs2 (mul_nonneg hLg0 (mul_nonneg hΓ0.le hsr))
  have hind0 : (0 : ℝ) ≤ (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
    split_ifs <;> norm_num
  have hindP0 : (0 : ℝ) ≤ (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) := by
    split_ifs <;> norm_num
  simp only [hv, and_true]
  by_cases hx2 : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  swap
  · -- outside the support of the annulus and of om: both sides vanish
    have hgt : 4 < ‖x‖ ^ 2 * mx_q hh A0 bb W v := mx_q_sq_gt hh0 hA hb hW x v (not_le.1 hx2)
    have h0 : mx_om hh A0 bb W x v = 0 := mx_h_zero hgt.le
    have hd : fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e) = 0 := by
      rw [mx_om_fderiv_x, mx_deriv_zero_of (Or.inr hgt), zero_mul]
    have hi1 : ¬ ‖x‖ ≤ mx_pw hh A0 bb W v := fun h => by linarith [not_le.1 hx2]
    have hi2 : ¬ (mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v) :=
      fun h => absurd h.2 hx2
    rw [mx_ge_fderiv_x vs W Wr M hh A0 bb ε s2 hε x v (v - e), hd, h0]
    simp [hi1, hi2]
  -- inside the support
  have hGx : ‖mx_G ε x‖ ≤ 1 + Real.log (1 + 8 * hh / ε) :=
    mx_G_le_Lg hh0 hε x (by linarith)
  have hGE : |inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v)| ≤
      (1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hGx hEn (norm_nonneg _) hLg0)
  have hIψ : |inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
      2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v))| ≤
      3 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v))) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hGE
    have hX0 : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v)) :=
      mul_nonneg hLg0 (mul_nonneg hΓ0.le hsr)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hDom : |fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e)| ≤
      |Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
    refine (hCom0 hh A0 bb W x (v - e) v hW hW1 hA hb hh0).trans ?_
    have hk : Com0 * ‖v - e‖ / mx_pw hh A0 bb W v ≤ |Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v :=
      div_le_div_of_nonneg_right (mul_le_mul (le_abs_self Com0) hy (norm_nonneg _) (abs_nonneg _))
        hpw.le
    exact mul_le_mul_of_nonneg_right hk hind0
  have hprod : |fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e) *
      (inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
        2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v)))| ≤
      (|Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) *
      (3 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v)))) := by
    rw [abs_mul]
    exact mul_le_mul hDom hIψ (abs_nonneg _)
      (mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) hpw.le) hind0)
  have hT1 : -((|Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) *
      (3 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v))))) ≤
      fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e) *
        (inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
          2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v))) := by
    linarith [neg_abs_le (fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e) *
      (inner ℝ (mx_G ε x) (mx_E2 vs W Wr M v) -
        2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr v) * (mx_chi W v * mx_Gam vs W M v))))]
  -- transport term
  have hDGx : ‖fderiv ℝ (mx_G ε) x‖ ≤
      |CG0| * (2 * (1 + Real.log (1 + 8 * hh / ε))) / (ε + ‖x‖) := by
    refine (hCG0 ε hε x).trans ?_
    have hL0 : 0 ≤ 1 + Real.log (1 + ‖x‖ / ε) := by
      linarith [mx_log_nonneg hε (ρ := ‖x‖) (norm_nonneg x)]
    have hLgx : 1 + Real.log (1 + ‖x‖ / ε) ≤ 2 * (1 + Real.log (1 + 8 * hh / ε)) := by
      have hlog := mx_log_le hε (a := 8 * hh) (by positivity) (norm_nonneg x)
        (show ‖x‖ ≤ ε + 8 * hh by linarith)
      linarith
    refine div_le_div_of_nonneg_right ?_ hεx.le
    exact mul_le_mul (le_abs_self CG0) hLgx hL0 (abs_nonneg _)
  have hDGe : |inner ℝ (fderiv ℝ (mx_G ε) x e) v| ≤
      2 * |CG0| * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ * ‖v‖ / (ε + ‖x‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h1 : ‖fderiv ℝ (mx_G ε) x e‖ ≤ ‖fderiv ℝ (mx_G ε) x‖ * ‖e‖ :=
      ContinuousLinearMap.le_opNorm _ _
    calc ‖fderiv ℝ (mx_G ε) x e‖ * ‖v‖ ≤ (‖fderiv ℝ (mx_G ε) x‖ * ‖e‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (|CG0| * (2 * (1 + Real.log (1 + 8 * hh / ε))) / (ε + ‖x‖) * ‖e‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDGx (norm_nonneg _))
            (norm_nonneg _)
      _ = 2 * |CG0| * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ * ‖v‖ / (ε + ‖x‖) := by ring
  have hX : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ := mul_nonneg hLg0 (norm_nonneg _)
  have hkey : 4 * |CG0| * ((1 + Real.log (1 + 8 * hh / ε)) * ‖e‖) ≤ c₀ * ‖v‖ := by
    calc 4 * |CG0| * ((1 + Real.log (1 + 8 * hh / ε)) * ‖e‖)
        ≤ C * c₀ * ((1 + Real.log (1 + 8 * hh / ε)) * ‖e‖) :=
          mul_le_mul_of_nonneg_right hC2 hX
      _ = c₀ * (C * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖) := by ring
      _ ≤ c₀ * ‖v‖ := mul_le_mul_of_nonneg_left hCe hc₀.le
  have hK : 2 * |CG0| * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ * ‖v‖ / (ε + ‖x‖) ≤
      c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖) := by
    refine div_le_div_of_nonneg_right ?_ hεx.le
    nlinarith [mul_le_mul_of_nonneg_right hkey (norm_nonneg v)]
  have hB : inner ℝ (mx_E2 vs W Wr M v) (fderiv ℝ (mx_G ε) x (v - e)) =
      mx_Fe vs W Wr M v *
        (inner ℝ (fderiv ℝ (mx_G ε) x v) v - inner ℝ (fderiv ℝ (mx_G ε) x e) v) := by
    rw [hE2, real_inner_smul_left, map_sub, inner_sub_right,
      real_inner_comm (fderiv ℝ (mx_G ε) x v) v, real_inner_comm (fderiv ℝ (mx_G ε) x e) v]
  have hB1 : mx_Fe vs W Wr M v * (c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖)) ≤
      inner ℝ (mx_E2 vs W Wr M v) (fderiv ℝ (mx_G ε) x (v - e)) := by
    rw [hB]
    have hL := hDG ε hε x v
    have hR := (abs_le.1 hDGe).2
    have hsplit : c₀ * ‖v‖ ^ 2 / (ε + ‖x‖) = 2 * (c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖)) := by ring
    apply mul_le_mul_of_nonneg_left _ hF0
    linarith
  have hB1nn : 0 ≤ inner ℝ (mx_E2 vs W Wr M v) (fderiv ℝ (mx_G ε) x (v - e)) :=
    le_trans (mul_nonneg hF0 (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hεx.le)) hB1
  have hom0 : 0 ≤ mx_om hh A0 bb W x v := mx_h_nonneg _
  have hA1 : (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1 : ℝ) else 0) *
      (mx_Fe vs W Wr M v * (c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖))) ≤
      mx_om hh A0 bb W x v * inner ℝ (mx_E2 vs W Wr M v) (fderiv ℝ (mx_G ε) x (v - e)) := by
    by_cases h1 : ‖x‖ ≤ mx_pw hh A0 bb W v
    · have hom1 : mx_om hh A0 bb W x v = 1 := by
        unfold mx_om
        exact mx_h_one (mx_q_sq_le1 hpw x h1)
      simp only [h1, if_true, one_mul, hom1]
      linarith [hB1]
    · simp only [h1, if_false, zero_mul]
      exact mul_nonneg hom0 hB1nn
  -- assembling the three pieces
  have A2 := mul_le_mul_of_nonneg_left hA1 hs2
  have e1 : c₀ / 2 * s2 * mx_Fe vs W Wr M v * ‖v‖ ^ 2 / (ε + ‖x‖) *
        (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1 : ℝ) else 0) =
      s2 * ((if ‖x‖ ≤ mx_pw hh A0 bb W v then (1 : ℝ) else 0) *
        (mx_Fe vs W Wr M v * (c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖)))) := by
    ring
  have hT2 := mul_le_mul_of_nonneg_left hT1 hs2
  rw [mul_neg] at hT2
  have hR : 0 ≤ s2 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v) * ‖v‖ /
      mx_pw hh A0 bb W v) *
      (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) :=
    mul_nonneg hs2 (mul_nonneg (mul_nonneg hLg0
      (div_nonneg (mul_nonneg (mul_nonneg hΓ0.le hsr) (norm_nonneg v)) hpw.le)) hind0)
  have C2 : s2 * (|Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) *
      (3 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v))))) ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * ‖v‖ * √(mx_c Wr v) /
        mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
    have key : s2 * (|Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) *
        (3 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v))))) =
        6 * |Com0| * (s2 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v) * ‖v‖ /
          mx_pw hh A0 bb W v) *
          (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0))) := by
      ring
    have key2 : C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * ‖v‖ * √(mx_c Wr v) /
        mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) =
        C * (s2 * ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v) * ‖v‖ /
          mx_pw hh A0 bb W v) *
          (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0))) := by
      ring
    rw [key, key2]
    exact mul_le_mul_of_nonneg_right hC3 hR
  rw [mx_ge_fderiv_x vs W Wr M hh A0 bb ε s2 hε x v (v - e), mul_add s2]
  linarith [A2, e1, hT2, C2]

end ChaosF.Proofs
