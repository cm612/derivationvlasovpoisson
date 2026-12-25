module

public import ChaosF.Section3.Proofs.MxG1C2

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_q_sq_le1 {p : ℝ} (hp : 0 < p) (x : Pos) (h : ‖x‖ ≤ p) :
    ‖x‖ ^ 2 * p ^ (-2 : ℝ) ≤ 1 := by
  rw [mx_q_eq hp, ← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith [norm_nonneg x]

lemma mx_gs_fderiv_x (vs W : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (hε : 0 < ε) (x v y : Pos) :
    fderiv ℝ (fun x' => mx_gs vs W M hh A0 bb ε s2 x' v) x y =
      s2 * (fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x y * inner ℝ (mx_G ε x) (mx_E vs W M v) +
        mx_om hh A0 bb W x v * inner ℝ (mx_E vs W M v) (fderiv ℝ (mx_G ε) x y)) := by
  have hOm : ContDiff ℝ (⊤ : ℕ∞) (fun x' : Pos => mx_om hh A0 bb W x' v) :=
    mx_h_contDiff.comp ((contDiff_norm_sq ℝ).mul contDiff_const)
  have hO : HasFDerivAt (fun x' => mx_om hh A0 bb W x' v)
      (fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x) x :=
    ((hOm.differentiable (by simp)) x).hasFDerivAt
  have hG : HasFDerivAt (mx_G ε) (fderiv ℝ (mx_G ε) x) x :=
    (mx_G_differentiableAt hε x).hasFDerivAt
  have hI : HasFDerivAt (fun x' => inner ℝ (mx_G ε x') (mx_E vs W M v))
      ((innerSL ℝ (mx_E vs W M v)).comp (fderiv ℝ (mx_G ε) x)) x := by
    have h := (innerSL ℝ (mx_E vs W M v)).hasFDerivAt.comp x hG
    convert h using 1
    funext x'
    simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  have hfun : (fun x' => mx_gs vs W M hh A0 bb ε s2 x' v) =
      fun x' => s2 * (mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x') (mx_E vs W M v)) := by
    funext x'
    unfold mx_gs
    ring
  have hP : HasFDerivAt (fun x' => s2 * (mx_om hh A0 bb W x' v * inner ℝ (mx_G ε x') (mx_E vs W M v)))
      (s2 • (mx_om hh A0 bb W x v • ((innerSL ℝ (mx_E vs W M v)).comp (fderiv ℝ (mx_G ε) x)) +
        inner ℝ (mx_G ε x) (mx_E vs W M v) • fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x)) x :=
    (hO.mul hI).const_mul s2
  rw [hfun, hP.fderiv]
  simp [innerSL_apply_apply, smul_eq_mul] <;> ring

theorem mx_gs_a3 : ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ (M : ℕ) (vs W hh A0 bb ε s2 : ℝ) (x v e : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    C * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ ≤ ‖v‖ →
    c₁ * s2 * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v *
        (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) / (ε + ‖x‖) -
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v /
        mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) ≤
      fderiv ℝ (fun x' => mx_gs vs W M hh A0 bb ε s2 x' v) x (v - e) := by
  obtain ⟨c₀, hc₀, hDG⟩ := mx_DG_lower
  obtain ⟨CG0, hCG0⟩ := mx_DG_upper
  obtain ⟨Com0, hCom0⟩ := mx_om_dx_bound
  obtain ⟨C, hC1, hC2, hC3⟩ : ∃ C : ℝ, 1 ≤ C ∧ 4 * |CG0| ≤ C * c₀ ∧ 2 * |Com0| ≤ C := by
    have hm : 4 * |CG0| / c₀ ≤ max (max 1 (4 * |CG0| / c₀)) (2 * |Com0|) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨max (max 1 (4 * |CG0| / c₀)) (2 * |Com0|),
      le_trans (le_max_left _ _) (le_max_left _ _), ?_, le_max_right _ _⟩
    exact (div_le_iff₀ hc₀).1 hm
  refine ⟨c₀ / 2, C, by positivity, fun M vs W hh A0 bb ε s2 x v e hW hW1 hvs hA hb hh0 hε hs2 hCe => ?_⟩
  have hLg1 : 1 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    linarith [mx_log_nonneg hε (ρ := 8 * hh) (by positivity)]
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by linarith
  have hpw : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hpwle : mx_pw hh A0 bb W v ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
  have hΓ : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hc : 0 < mx_c W v := by unfold mx_c; positivity
  have hεx : 0 < ε + ‖x‖ := by positivity
  have hne : ‖e‖ ≤ ‖v‖ := by
    have h1 : (1 : ℝ) ≤ C * (1 + Real.log (1 + 8 * hh / ε)) := by nlinarith
    nlinarith [norm_nonneg e]
  have hy : ‖v - e‖ ≤ 2 * ‖v‖ := by linarith [norm_sub_le v e]
  have hEv : mx_E vs W M v = (mx_Gam vs W M v * mx_c W v) • v :=
    congrFun (mx_E_eq_smul vs W M) v
  have hEn : ‖mx_E vs W M v‖ = mx_Gam vs W M v * mx_c W v * ‖v‖ := by
    rw [hEv, norm_smul, Real.norm_of_nonneg (mul_nonneg hΓ.le hc.le)]
  by_cases hx2 : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  swap
  · -- outside the support: the x-derivative vanishes
    have hgt : 4 < ‖x‖ ^ 2 * mx_q hh A0 bb W v := mx_q_sq_gt hh0 hA hb hW x v (not_le.1 hx2)
    have h0 : mx_om hh A0 bb W x v = 0 := mx_h_zero hgt.le
    have hd : ∀ y : Pos, fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x y = 0 := fun y => by
      rw [mx_om_fderiv_x, mx_deriv_zero_of (Or.inr hgt), zero_mul]
    have hi1 : ¬ ‖x‖ ≤ mx_pw hh A0 bb W v := fun h => by linarith [not_le.1 hx2]
    have hi2 : ¬ (mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v) :=
      fun h => absurd h.2 hx2
    rw [mx_gs_fderiv_x vs W M hh A0 bb ε s2 hε, hd, h0]
    simp [hi1, hi2]
  -- inside the support
  have hind0 : (0 : ℝ) ≤ (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
    split_ifs <;> norm_num
  have hLgx : 1 + Real.log (1 + ‖x‖ / ε) ≤ 2 * (1 + Real.log (1 + 8 * hh / ε)) := by
    have hlog := mx_log_le hε (a := 8 * hh) (by positivity) (norm_nonneg x)
      (show ‖x‖ ≤ ε + 8 * hh by linarith)
    linarith
  have hGx : ‖mx_G ε x‖ ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    refine (mx_G_norm hε x).trans (mx_log_le hε (by positivity) (by positivity) ?_)
    have h1 := mx_rho_le hε x
    linarith
  have hG1 : |inner ℝ (mx_G ε x) (mx_E vs W M v)| ≤
      (1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * mx_c W v * ‖v‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hGx hEn.le (norm_nonneg _) hLg0)
  have hDom : |fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e)| ≤
      |Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
    refine (hCom0 hh A0 bb W x (v - e) v hW hW1 hA hb hh0).trans ?_
    have hk : Com0 * ‖v - e‖ / mx_pw hh A0 bb W v ≤ |Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v :=
      div_le_div_of_nonneg_right (mul_le_mul (le_abs_self Com0) hy (norm_nonneg _) (abs_nonneg _))
        hpw.le
    exact mul_le_mul_of_nonneg_right hk hind0
  have hT1 : -(2 * |Com0| * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * mx_c W v *
        ‖v‖ ^ 2 / mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) ≤
      fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e) *
        inner ℝ (mx_G ε x) (mx_E vs W M v) := by
    have hab : |fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e) *
        inner ℝ (mx_G ε x) (mx_E vs W M v)| ≤
        (|Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v *
          (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) *
        ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * mx_c W v * ‖v‖)) := by
      rw [abs_mul]
      refine mul_le_mul hDom hG1 (abs_nonneg _) ?_
      exact mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) hpw.le) hind0
    have e1 : (|Com0| * (2 * ‖v‖) / mx_pw hh A0 bb W v *
          (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) *
        ((1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * mx_c W v * ‖v‖)) =
        2 * |Com0| * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * mx_c W v *
          ‖v‖ ^ 2 / mx_pw hh A0 bb W v *
          (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
      ring
    linarith [neg_abs_le (fderiv ℝ (fun x' => mx_om hh A0 bb W x' v) x (v - e) *
      inner ℝ (mx_G ε x) (mx_E vs W M v))]
  -- lower bound for the transport term
  have hDGx : ‖fderiv ℝ (mx_G ε) x‖ ≤
      |CG0| * (2 * (1 + Real.log (1 + 8 * hh / ε))) / (ε + ‖x‖) := by
    refine (hCG0 ε hε x).trans ?_
    have hL0 : 0 ≤ 1 + Real.log (1 + ‖x‖ / ε) := by
      linarith [mx_log_nonneg hε (ρ := ‖x‖) (norm_nonneg x)]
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
  have hB : inner ℝ (mx_E vs W M v) (fderiv ℝ (mx_G ε) x (v - e)) =
      mx_Gam vs W M v * mx_c W v *
        (inner ℝ (fderiv ℝ (mx_G ε) x v) v - inner ℝ (fderiv ℝ (mx_G ε) x e) v) := by
    rw [hEv, real_inner_smul_left, map_sub, inner_sub_right,
      real_inner_comm (fderiv ℝ (mx_G ε) x v) v, real_inner_comm (fderiv ℝ (mx_G ε) x e) v]
  have hB1 : mx_Gam vs W M v * mx_c W v * (c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖)) ≤
      inner ℝ (mx_E vs W M v) (fderiv ℝ (mx_G ε) x (v - e)) := by
    rw [hB]
    have hL := hDG ε hε x v
    have hR := (abs_le.1 hDGe).2
    have hsplit : c₀ * ‖v‖ ^ 2 / (ε + ‖x‖) = 2 * (c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖)) := by ring
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΓ.le hc.le)
    linarith
  have hB1nn : 0 ≤ inner ℝ (mx_E vs W M v) (fderiv ℝ (mx_G ε) x (v - e)) :=
    le_trans (mul_nonneg (mul_nonneg hΓ.le hc.le) (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      hεx.le)) hB1
  have hom0 : 0 ≤ mx_om hh A0 bb W x v := mx_h_nonneg _
  have hA1 : (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1 : ℝ) else 0) *
      (mx_Gam vs W M v * mx_c W v * (c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖))) ≤
      mx_om hh A0 bb W x v * inner ℝ (mx_E vs W M v) (fderiv ℝ (mx_G ε) x (v - e)) := by
    by_cases h1 : ‖x‖ ≤ mx_pw hh A0 bb W v
    · have hom1 : mx_om hh A0 bb W x v = 1 := by
        unfold mx_om
        exact mx_h_one (mx_q_sq_le1 hpw x h1)
      simp only [h1, if_true, one_mul, hom1]
      linarith [hB1]
    · simp only [h1, if_false, zero_mul]
      exact mul_nonneg hom0 hB1nn
  have hQ : 0 ≤ s2 * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v /
      mx_pw hh A0 bb W v *
      (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs2 hLg0) hΓ.le)
      (sq_nonneg _)) hc.le) hpw.le) hind0
  have hCQ : 2 * |Com0| * (s2 * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * ‖v‖ ^ 2 *
      mx_c W v / mx_pw hh A0 bb W v *
      (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) ≤
      C * (s2 * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * ‖v‖ ^ 2 *
      mx_c W v / mx_pw hh A0 bb W v *
      (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) :=
    mul_le_mul_of_nonneg_right hC3 hQ
  have hA2 := mul_le_mul_of_nonneg_left hA1 hs2
  have hB2 := mul_le_mul_of_nonneg_left hT1 hs2
  have e2 : C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v /
        mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) =
      C * (s2 * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * ‖v‖ ^ 2 *
      mx_c W v / mx_pw hh A0 bb W v *
      (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) := by
    ring
  have e1 : c₀ / 2 * s2 * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c W v *
        (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) / (ε + ‖x‖) =
      s2 * ((if ‖x‖ ≤ mx_pw hh A0 bb W v then (1 : ℝ) else 0) *
        (mx_Gam vs W M v * mx_c W v * (c₀ / 2 * ‖v‖ ^ 2 / (ε + ‖x‖)))) := by
    ring
  have e3 : s2 * (2 * |Com0| * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * mx_c W v *
        ‖v‖ ^ 2 / mx_pw hh A0 bb W v *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) =
      2 * |Com0| * (s2 * (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * ‖v‖ ^ 2 *
      mx_c W v / mx_pw hh A0 bb W v *
      (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) := by
    ring
  rw [mx_gs_fderiv_x vs W M hh A0 bb ε s2 hε, e1, e2]
  linarith [hA2, hB2, hCQ, e3]



end ChaosF.Proofs
