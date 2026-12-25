module

public import ChaosF.Section3.Proofs.MxG2A2a

/-! # Part F, Section 3: the additional test, part A2 (FILE MxG2A2, prefix `mx_`)

k2 (`mx_E2_fderiv_bound`): the derivative of `E2` minus `F2 · id`; b1 (`mx_ge_b1`): the bound
on the `v`-derivatives of `ge`. The statements k1 (`mx_E2_bound`) and the first derivative of
`χΓ` (`mx_chiG_fderiv`) are in `MxG2A2a`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- k2: `‖fderiv E2 v − F2 v • id‖ ≤ C Γ ‖v‖² c_{Wr}² 1(‖v‖ ≤ 2W)`. -/
theorem mx_E2_fderiv_bound (M : ℕ) : ∃ C : ℝ, ∀ (vs W Wr : ℝ) (v : Pos), 0 < W → 0 < Wr →
    Wr ≤ W → 0 ≤ vs → ‖fderiv ℝ (mx_E2 vs W Wr M) v - mx_Fe vs W Wr M v • ContinuousLinearMap.id ℝ Pos‖ ≤
      C * mx_Gam vs W M v * ‖v‖ ^ 2 * mx_c Wr v ^ 2 * (if ‖v‖ ≤ 2 * W then 1 else 0) := by
  obtain ⟨Cd, hCd⟩ := mx_chiG_fderiv M
  obtain ⟨CΓ, hΓs⟩ := mx_Gam_sym M
  refine ⟨|Cd| + 2, fun vs W Wr v hW hWr hWWr hvs => ?_⟩
  have hΓ0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hΓc : ContDiff ℝ (⊤ : ℕ∞) (mx_Gam vs W M) := (hΓs vs W hW hvs).2.1
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (mx_chi W) :=
    mx_h_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)
  have hcs : ContDiff ℝ (⊤ : ℕ∞) (fun y => mx_chi W y * mx_Gam vs W M y) := hχs.mul hΓc
  have hcd : DifferentiableAt ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v :=
    (hcs.differentiable (by simp)) v
  have hJr : DifferentiableAt ℝ (mx_J Wr) v := ((mx_J_contDiff hWr.ne').differentiable (by simp)) v
  have hJw : DifferentiableAt ℝ (mx_J W) v := ((mx_J_contDiff hW.ne').differentiable (by simp)) v
  have hgd : DifferentiableAt ℝ (fun y => mx_J Wr y - mx_J W y) v := hJr.sub hJw
  have hfs : fderiv ℝ (mx_E2 vs W Wr M) v = (mx_chi W v * mx_Gam vs W M v) •
      fderiv ℝ (fun y => mx_J Wr y - mx_J W y) v +
      (fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v).smulRight (mx_J Wr v - mx_J W v) :=
    fderiv_smul hcd hgd
  have hDg : fderiv ℝ (fun y => mx_J Wr y - mx_J W y) v =
      (mx_c Wr v - mx_c W v) • ContinuousLinearMap.id ℝ Pos -
        (2 * (mx_c Wr v ^ 2 - mx_c W v ^ 2)) • (innerSL ℝ v).smulRight v := by
    have h : fderiv ℝ (fun y => mx_J Wr y - mx_J W y) v =
        fderiv ℝ (mx_J Wr) v - fderiv ℝ (mx_J W) v := fderiv_sub hJr hJw
    refine ContinuousLinearMap.ext fun w => ?_
    rw [h]
    simp [mx_DJ hW.ne', mx_DJ hWr.ne', innerSL_apply_apply]
    module
  have hJv : mx_J Wr v - mx_J W v = (mx_c Wr v - mx_c W v) • v := by
    simp only [mx_J, sub_smul]
  have hcc0 : 0 ≤ mx_c W v := by unfold mx_c; positivity
  have hcW : mx_c W v ≤ mx_c Wr v := mx_c_le_of hWr hWWr v
  have hcr0 : 0 ≤ mx_c Wr v := by unfold mx_c; positivity
  have hdiff0 : 0 ≤ mx_c Wr v - mx_c W v := sub_nonneg.2 hcW
  have ht0 : (0 : ℝ) ≤ (if ‖v‖ ≤ 2 * W then 1 else 0) := by split_ifs <;> norm_num
  have hχ0 : 0 ≤ mx_chi W v := mx_h_nonneg _
  have hmain : fderiv ℝ (mx_E2 vs W Wr M) v - mx_Fe vs W Wr M v • ContinuousLinearMap.id ℝ Pos =
      (fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v).smulRight (mx_J Wr v - mx_J W v) -
        ((mx_chi W v * mx_Gam vs W M v) * (2 * (mx_c Wr v ^ 2 - mx_c W v ^ 2))) •
          (innerSL ℝ v).smulRight v := by
    rw [hfs, hDg]
    unfold mx_Fe
    rw [hJv]
    module
  rw [hmain]
  have hP : ‖(innerSL ℝ v).smulRight v‖ ≤ ‖v‖ ^ 2 := by
    have h := mx_smulRight_norm_le (innerSL ℝ v) v
    rw [innerSL_apply_norm] at h
    rw [sq]; exact h
  have hX0 : 0 ≤ mx_Gam vs W M v * ‖v‖ * mx_c Wr v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg (mul_nonneg hΓ0.le (norm_nonneg v)) hcr0) ht0
  have hDc := hCd vs W Wr v hW hWr hWWr hvs
  have hDc' : ‖fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v‖ ≤
      |Cd| * (mx_Gam vs W M v * ‖v‖ * mx_c Wr v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) := by
    calc _ ≤ Cd * (mx_Gam vs W M v * ‖v‖ * mx_c Wr v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) := by
          refine hDc.trans (le_of_eq ?_); ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self Cd) hX0
  have hJn : ‖mx_J Wr v - mx_J W v‖ = (mx_c Wr v - mx_c W v) * ‖v‖ := by
    rw [hJv, norm_smul, Real.norm_of_nonneg hdiff0]
  have hcS : ‖(fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v).smulRight
      (mx_J Wr v - mx_J W v)‖ ≤
      ‖fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v‖ * ((mx_c Wr v - mx_c W v) * ‖v‖) := by
    rw [← hJn]; exact mx_smulRight_norm_le _ _
  have hle : (mx_c Wr v - mx_c W v) * ‖v‖ ≤ mx_c Wr v * ‖v‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  have hterm1 : ‖fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v‖ *
      ((mx_c Wr v - mx_c W v) * ‖v‖) ≤
      |Cd| * (mx_Gam vs W M v * ‖v‖ * mx_c Wr v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) *
        (mx_c Wr v * ‖v‖) :=
    mul_le_mul hDc' hle (mul_nonneg hdiff0 (norm_nonneg v)) (mul_nonneg (abs_nonneg _) hX0)
  have hχt : mx_chi W v * mx_Gam vs W M v ≤ (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * mx_Gam vs W M v :=
    mul_le_mul_of_nonneg_right (mx_chi_le_ind W hW v) hΓ0.le
  have h2 : 2 * (mx_c Wr v ^ 2 - mx_c W v ^ 2) ≤ 2 * mx_c Wr v ^ 2 := by
    nlinarith [sq_nonneg (mx_c W v)]
  have h3 : 0 ≤ 2 * (mx_c Wr v ^ 2 - mx_c W v ^ 2) := by nlinarith
  have ha0 : 0 ≤ (mx_chi W v * mx_Gam vs W M v) * (2 * (mx_c Wr v ^ 2 - mx_c W v ^ 2)) :=
    mul_nonneg (mul_nonneg hχ0 hΓ0.le) h3
  have ha_le : (mx_chi W v * mx_Gam vs W M v) * (2 * (mx_c Wr v ^ 2 - mx_c W v ^ 2)) ≤
      (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * mx_Gam vs W M v * (2 * mx_c Wr v ^ 2) := by
    calc _ ≤ (mx_chi W v * mx_Gam vs W M v) * (2 * mx_c Wr v ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hχ0 hΓ0.le)
      _ ≤ ((if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * mx_Gam vs W M v) * (2 * mx_c Wr v ^ 2) :=
          mul_le_mul_of_nonneg_right hχt (by positivity)
      _ = _ := by ring
  have hT : ‖((mx_chi W v * mx_Gam vs W M v) * (2 * (mx_c Wr v ^ 2 - mx_c W v ^ 2))) •
      (innerSL ℝ v).smulRight v‖ ≤
      (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * mx_Gam vs W M v * (2 * mx_c Wr v ^ 2) * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ha0]
    exact (mul_le_mul_of_nonneg_left hP ha0).trans (mul_le_mul_of_nonneg_right ha_le (sq_nonneg _))
  calc _ ≤ ‖(fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v).smulRight
        (mx_J Wr v - mx_J W v)‖ + _ := norm_sub_le _ _
    _ ≤ |Cd| * (mx_Gam vs W M v * ‖v‖ * mx_c Wr v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) *
          (mx_c Wr v * ‖v‖) + (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * mx_Gam vs W M v *
          (2 * mx_c Wr v ^ 2) * ‖v‖ ^ 2 :=
        add_le_add (hcS.trans hterm1) hT
    _ = _ := by ring


/-- b1: `‖D_v^m ge‖ ≤ C Lg s2 Γ √c_{Wr}^{m+1} 1(‖x‖ ≤ 2 pw ∧ ‖v‖ ≤ 2W)`. -/
theorem mx_ge_b1 (M : ℕ) : ∃ C : ℝ, ∀ (vs W Wr hh A0 bb ε s2 : ℝ) (x v : Pos) (m : ℕ),
    0 < W → 0 < Wr → Wr ≤ W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    m ≤ 3 → ‖iteratedFDeriv ℝ m (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') v‖ ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c Wr v) ^ (m + 1) *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then 1 else 0) := by
  obtain ⟨Com, hCom⟩ := mx_om_bound
  obtain ⟨CE2, hCE2⟩ := mx_E2_bound M
  obtain ⟨Cχ, hCχ⟩ := mx_chiG_bound M
  obtain ⟨K, hK⟩ := mx_sqrtc_iter
  obtain ⟨Kq, hKq⟩ := mx_q_sym
  obtain ⟨CΓ, hΓs⟩ := mx_Gam_sym M
  refine ⟨8 * |Com| * (|CE2| + 16 * |Cχ| * |K|),
    fun vs W Wr hh A0 bb ε s2 x v m hW hWr hWWr hW1 hvs hA hb hh0 hε hs2 hm => ?_⟩
  have hqS := hKq hh A0 bb W hW hW1 hA hb hh0
  have hq : ContDiff ℝ (⊤ : ℕ∞) (mx_q hh A0 bb W) := hqS.2.1
  have hΓ0 : 0 < mx_Gam vs W M v := mx_Gam_pos hW hvs M v
  have hΓc : ContDiff ℝ (⊤ : ℕ∞) (mx_Gam vs W M) := (hΓs vs W hW hvs).2.1
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have := mx_log_nonneg hε (ρ := 8 * hh) (by positivity)
    linarith
  have hr : 0 ≤ √(mx_c Wr v) := Real.sqrt_nonneg _
  have hcle : √(mx_c W v) ≤ √(mx_c Wr v) := Real.sqrt_le_sqrt (mx_c_le_of hWr hWWr v)
  have hχs : ContDiff ℝ (⊤ : ℕ∞) (mx_chi W) :=
    mx_h_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)
  have hcs : ContDiff ℝ (⊤ : ℕ∞) (fun y => mx_chi W y * mx_Gam vs W M y) := hχs.mul hΓc
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun y => √(mx_c Wr y)) :=
    (mx_c_contDiff hWr.ne').sqrt (fun v => inv_ne_zero (mx_c_ne hWr.ne' v))
  have hψs : ContDiff ℝ (⊤ : ℕ∞) (fun y => √(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y)) :=
    hsc.mul hcs
  have hE2 : ContDiff ℝ (⊤ : ℕ∞) (mx_E2 vs W Wr M) :=
    ((hχs.mul hΓc).smul ((mx_J_contDiff hWr.ne').sub (mx_J_contDiff hW.ne')))
  have hAbsC : ∀ t : ℝ, 0 ≤ t → |Cχ * mx_Gam vs W M v * t| = |Cχ| * mx_Gam vs W M v * t := by
    intro t ht
    rw [abs_mul, abs_mul, abs_of_nonneg hΓ0.le, abs_of_nonneg ht]
  by_cases hx : ‖x‖ ≤ 2 * mx_pw hh A0 bb W v
  · -- main case: the x-cutoff is one
    have hind : (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) =
        (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) := by
      by_cases hv : ‖v‖ ≤ 2 * W <;> simp [hx, hv]
    rw [hind]
    have ht0 : (0 : ℝ) ≤ (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hpw : mx_pw hh A0 bb W v ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
    have hG : ‖mx_G ε x‖ ≤ 1 + Real.log (1 + 8 * hh / ε) :=
      mx_G_le_Lg hh0 hε x (by linarith)
    have hom : ContDiff ℝ (⊤ : ℕ∞) (fun y => mx_om hh A0 bb W x y) :=
      mx_h_contDiff.comp (contDiff_const.mul hq)
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y => s2 • mx_om hh A0 bb W x y) := hom.const_smul s2
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y => inner ℝ (mx_G ε x) (mx_E2 vs W Wr M y) -
        2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y))) :=
      (contDiff_const.inner ℝ hE2).sub (contDiff_const.mul hψs)
    have hfun : (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') = fun y =>
        (fun y' => s2 • mx_om hh A0 bb W x y') y * (fun y => inner ℝ (mx_G ε x) (mx_E2 vs W Wr M y) -
          2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y))) y := by
      funext y
      simp only [mx_ge, smul_eq_mul]
    have hψb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j
        (fun y => √(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y)) v‖ ≤
          8 * (|Cχ| * mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) * |K| *
            √(mx_c Wr v) ^ (j + 1) := by
      intro j hj
      have hψeq : (fun y => √(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y)) =
          fun y => (mx_chi W y * mx_Gam vs W M y) * √(mx_c Wr y) :=
        funext fun y => mul_comm _ _
      rw [hψeq]
      have hfb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i
          (fun y => mx_chi W y * mx_Gam vs W M y) v‖ ≤
          (Cχ * mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) * √(mx_c Wr v) ^ i :=
        fun i hi => le_of_le_of_eq (hCχ vs W Wr v hW hWr hWWr hvs i hi) (by ring)
      have hgb : ∀ i : ℕ, i ≤ 3 → ‖iteratedFDeriv ℝ i (fun y => √(mx_c Wr y)) v‖ ≤
          K * √(mx_c Wr v) ^ (i + 1) := fun i hi => hK Wr v i hWr hi
      have h := mx_leib_bound hcs hsc hr hfb hgb j hj
      rw [hAbsC _ ht0] at h
      exact h
    have hgbH : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => inner ℝ (mx_G ε x) (mx_E2 vs W Wr M y) -
        2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y))) v‖ ≤
        (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) *
          (|CE2| + 16 * |Cχ| * |K|) * √(mx_c Wr v) ^ (j + 1) := by
      intro j hj
      have hinC : ContDiffAt ℝ j (fun y => inner ℝ (mx_G ε x) (mx_E2 vs W Wr M y)) v :=
        ((contDiff_const.inner ℝ hE2).contDiffAt (x := v)).of_le (by exact_mod_cast le_top)
      have hbC : ContDiffAt ℝ j (fun y => 2 * (1 + Real.log (1 + 8 * hh / ε)) *
          (√(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y))) v :=
        ((contDiff_const.mul hψs).contDiffAt (x := v)).of_le (by exact_mod_cast le_top)
      have hsplit : (fun y => inner ℝ (mx_G ε x) (mx_E2 vs W Wr M y) -
          2 * (1 + Real.log (1 + 8 * hh / ε)) * (√(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y))) =
          (fun y => inner ℝ (mx_G ε x) (mx_E2 vs W Wr M y)) -
            (fun y => 2 * (1 + Real.log (1 + 8 * hh / ε)) *
              (√(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y))) := rfl
      rw [hsplit, iteratedFDeriv_sub_apply (i := j) hinC hbC]
      have hin : ‖iteratedFDeriv ℝ j (fun y => inner ℝ (mx_G ε x) (mx_E2 vs W Wr M y)) v‖ ≤
          (1 + Real.log (1 + 8 * hh / ε)) * (CE2 * mx_Gam vs W M v * √(mx_c Wr v) ^ (j + 1) *
            (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) :=
        (mx_ginner_iter (mx_G ε x) hE2 v j).trans
          (mul_le_mul hG (hCE2 vs W Wr v hW hWr hWWr hvs j hj) (norm_nonneg _) hLg0)
      have hbd : ‖iteratedFDeriv ℝ j (fun y => 2 * (1 + Real.log (1 + 8 * hh / ε)) *
          (√(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y))) v‖ ≤
          2 * (1 + Real.log (1 + 8 * hh / ε)) * (8 * (|Cχ| * mx_Gam vs W M v *
            (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) * |K| * √(mx_c Wr v) ^ (j + 1)) := by
        have hc : (fun y => 2 * (1 + Real.log (1 + 8 * hh / ε)) *
            (√(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y))) =
            (2 * (1 + Real.log (1 + 8 * hh / ε))) •
              (fun y => √(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y)) := rfl
        rw [hc, iteratedFDeriv_const_smul_apply
          ((hψs.contDiffAt (x := v)).of_le (by exact_mod_cast le_top)), norm_smul,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (1 + Real.log (1 + 8 * hh / ε)))]
        exact mul_le_mul_of_nonneg_left (hψb j hj) (by linarith)
      have hP : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
          (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * √(mx_c Wr v) ^ (j + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hLg0 hΓ0.le) ht0) (pow_nonneg hr _)
      have key := mul_le_mul_of_nonneg_left (le_abs_self CE2) hP
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ (1 + Real.log (1 + 8 * hh / ε)) * (CE2 * mx_Gam vs W M v * √(mx_c Wr v) ^ (j + 1) *
              (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) +
            2 * (1 + Real.log (1 + 8 * hh / ε)) * (8 * (|Cχ| * mx_Gam vs W M v *
              (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) * |K| * √(mx_c Wr v) ^ (j + 1)) :=
          add_le_add hin hbd
        _ ≤ _ := by nlinarith [key]
    have hBnn : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * mx_Gam vs W M v *
        (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * (|CE2| + 16 * |Cχ| * |K|) :=
      mul_nonneg (mul_nonneg (mul_nonneg hLg0 hΓ0.le) ht0) (by positivity)
    rw [hfun]
    refine (mx_leib_bound (A := s2 * |Com|) (B := (1 + Real.log (1 + 8 * hh / ε)) *
      mx_Gam vs W M v * (if ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * (|CE2| + 16 * |Cχ| * |K|))
      hf hg hr ?_ hgbH m hm).trans (le_of_eq ?_)
    · intro i hi
      have hsm : (fun y => s2 • mx_om hh A0 bb W x y) = s2 • (fun y => mx_om hh A0 bb W x y) := rfl
      rw [hsm, iteratedFDeriv_const_smul_apply (hom.contDiffAt (x := v) |>.of_le (by exact_mod_cast le_top)),
        norm_smul, Real.norm_of_nonneg hs2]
      have h1 := hCom hh A0 bb W x v hW hW1 hA hb hh0 i hi
      rw [if_pos hx, mul_one] at h1
      have h2 : ‖iteratedFDeriv ℝ i (fun y => mx_om hh A0 bb W x y) v‖ ≤
          |Com| * √(mx_c Wr v) ^ i :=
        h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self Com) (pow_nonneg (Real.sqrt_nonneg _) _)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hcle i) (abs_nonneg _)))
      calc s2 * ‖iteratedFDeriv ℝ i (fun y => mx_om hh A0 bb W x y) v‖
          ≤ s2 * (|Com| * √(mx_c Wr v) ^ i) := mul_le_mul_of_nonneg_left h2 hs2
        _ = (s2 * |Com|) * √(mx_c Wr v) ^ i := by ring
    · rw [abs_of_nonneg (mul_nonneg hs2 (abs_nonneg _)), abs_of_nonneg hBnn]
      ring

  · -- the x-cutoff is zero: the function vanishes near v
    have hind : (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) = 0 :=
      if_neg (fun h => hx h.1)
    rw [hind, mul_zero]
    have hgt : 4 < ‖x‖ ^ 2 * mx_q hh A0 bb W v := mx_q_sq_gt hh0 hA hb hW x v (not_le.1 hx)
    have hev : (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [mx_om_eq_zero_near hqS hgt] with v' hv'
      simp [mx_ge, hv']
    have hz : mx_ge vs W Wr M hh A0 bb ε s2 x v = 0 :=
      mx_ge_zero vs W Wr M hh A0 bb ε s2 hW hA hb hh0 x v (Or.inl (le_of_lt (not_le.1 hx)))
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [norm_iteratedFDeriv_zero, hz]
    · rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
      simp


end ChaosF.Proofs
