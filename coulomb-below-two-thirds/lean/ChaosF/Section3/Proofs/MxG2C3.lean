module

public import ChaosF.Section3.Proofs.MxG2C
public import ChaosF.Section3.Proofs.MxG2B
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_g2_E2n (vs W Wr : ℝ) (M : ℕ) (v : Pos) (hW : 0 < W) (hWr : 0 < Wr) (hWWr : Wr ≤ W)
    (hvs : 0 ≤ vs) : ‖mx_E2 vs W Wr M v‖ ≤ mx_Gam vs W M v * √(mx_c Wr v) := by
  rw [mx_E2_eq_smul, norm_smul, Real.norm_of_nonneg (mx_Fe_nonneg vs W Wr M v hW hWr hWWr hvs)]
  exact mx_Fe_norm_le vs W Wr M v hW hWr hWWr hvs

lemma mx_g2_hEvn (vs W Wr : ℝ) (M : ℕ) (hh A0 ε : ℝ) (hW : 0 < W) (hWr : 0 < Wr) (hWWr : Wr ≤ W)
    (hvs : 0 ≤ vs) (hh0 : 0 < hh) (hε : 0 < ε) (y v : Pos) (hy : ‖y‖ ≤ 8 * hh) :
    |inner ℝ (mx_G ε y) (mx_E2 vs W Wr M v)| ≤
      (1 + Real.log (1 + 8 * hh / ε)) * (mx_Gam vs W M v * √(mx_c Wr v)) := by
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    linarith [mx_log_nonneg hε (ρ := 8 * hh) (by positivity)]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul (mx_G_le_Lg hh0 hε y hy) (mx_g2_E2n vs W Wr M v hW hWr hWWr hvs)
    (norm_nonneg _) hLg0

lemma mx_g2_bsing : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (hh A0 bb W Wr : ℝ) (x v K : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 →
    0 < bb → 0 < hh → 0 < Wr → Wr ≤ W →
    |fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v K| ≤
      Cb * √(mx_c Wr v) * ‖K‖ * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
  obtain ⟨C, hC0, hC⟩ := mx_b_le
  refine ⟨C, hC0, fun hh A0 bb W Wr x v K hW hW1 hA hb hh0 hWr hWWr => ?_⟩
  refine (hC hh A0 bb W x v K hW hW1 hA hb hh0).trans ?_
  have hs : √(mx_c W v) ≤ √(mx_c Wr v) := Real.sqrt_le_sqrt (mx_c_le_of hWr hWWr v)
  have hK := norm_nonneg K
  have hi : (0:ℝ) ≤ (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC0) hK) hi
  linarith

lemma mx_g2_bdiff : ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (hh A0 bb W Wr : ℝ) (x x' v K : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 →
    0 < bb → 0 < hh → 0 < Wr → Wr ≤ W →
    |fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v K - fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v K| ≤
      Cd * ‖x - x'‖ * √(mx_c Wr v) * ‖K‖ / mx_pw hh A0 bb W v *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
  obtain ⟨C, hC0, hC⟩ := mx_b_diff
  refine ⟨C, hC0, fun hh A0 bb W Wr x x' v K hW hW1 hA hb hh0 hWr hWWr => ?_⟩
  refine (hC hh A0 bb W x x' v K hW hW1 hA hb hh0).trans ?_
  have hcc := mx_c_le_of hWr hWWr v
  have hs : √(mx_c W v) ≤ √(mx_c Wr v) := Real.sqrt_le_sqrt hcc
  have hI : 0 ≤ ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => by split_ifs <;> norm_num)
  have hp : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hpre : 0 ≤ C * ‖x - x'‖ * ‖K‖ / mx_pw hh A0 bb W v :=
    div_nonneg (mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (norm_nonneg _)) hp.le
  have key := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hpre) hI
  have e1 : C * ‖x - x'‖ * √(mx_c W v) * ‖K‖ / mx_pw hh A0 bb W v *
      (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) =
      (C * ‖x - x'‖ * ‖K‖ / mx_pw hh A0 bb W v) * √(mx_c W v) *
        (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := by ring
  have e2 : C * ‖x - x'‖ * √(mx_c Wr v) * ‖K‖ / mx_pw hh A0 bb W v *
      (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) =
      (C * ‖x - x'‖ * ‖K‖ / mx_pw hh A0 bb W v) * √(mx_c Wr v) *
        (∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := by ring
  rw [e1, e2]
  exact key

lemma mx_g2_psi_d (M : ℕ) : ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ (vs W Wr : ℝ) (v K : Pos), 0 < W → 0 < Wr → Wr ≤ W →
    0 ≤ vs → ‖v‖ ≤ 2 * W →
    ‖fderiv ℝ (fun y => √(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y)) v K‖ ≤
      Kp * mx_Gam vs W M v * mx_c Wr v * ‖K‖ := by
  obtain ⟨Cg, hCg⟩ := mx_chiG_fderiv M
  obtain ⟨Ks, hKs⟩ := mx_sqrtc_iter
  refine ⟨|Cg| + |Ks|, by positivity, fun vs W Wr v K hW hWr hWWr hvs hv => ?_⟩
  obtain ⟨CΓ, hΓs⟩ := mx_Gam_sym M
  have hΓ : ContDiff ℝ (⊤ : ℕ∞) (mx_Gam vs W M) := (hΓs vs W hW hvs).2.1
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (mx_chi W) := mx_h_contDiff.comp ((contDiff_norm_sq ℝ).div_const _)
  have hsc : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => √(mx_c Wr y)) :=
    (mx_c_contDiff hWr.ne').sqrt (fun y => inv_ne_zero (mx_c_ne hWr.ne' y))
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => mx_chi W y * mx_Gam vs W M y) := hchi.mul hΓ
  have hc : 0 < mx_c Wr v := by unfold mx_c; positivity
  have hsq : √(mx_c Wr v) * √(mx_c Wr v) = mx_c Wr v := Real.mul_self_sqrt hc.le
  have hsn : 0 ≤ √(mx_c Wr v) := Real.sqrt_nonneg _
  have hΓn : 0 ≤ mx_Gam vs W M v := (mx_Gam_pos hW hvs M v).le
  have hsv : √(mx_c Wr v) * ‖v‖ ≤ 1 := by
    have h1 : (√(mx_c Wr v) * ‖v‖) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hc.le]; exact mx_c_mul_sq_le hWr v
    nlinarith [mul_nonneg hsn (norm_nonneg v)]
  have hgv : |mx_chi W v * mx_Gam vs W M v| ≤ mx_Gam vs W M v := by
    have hχ0 : 0 ≤ mx_chi W v := mx_h_nonneg _
    have hχ1 : mx_chi W v ≤ 1 := mx_h_le_one _
    rw [abs_of_nonneg (mul_nonneg hχ0 hΓn)]
    exact mul_le_of_le_one_left hΓn hχ1
  have hD1 := hCg vs W Wr v hW hWr hWWr hvs
  rw [if_pos hv, mul_one] at hD1
  have hD1' : ‖fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v‖ ≤ |Cg| * mx_Gam vs W M v * ‖v‖ * mx_c Wr v := by
    refine hD1.trans ?_
    have := mul_le_mul_of_nonneg_right (le_abs_self Cg) (by positivity : (0:ℝ) ≤ mx_Gam vs W M v * ‖v‖ * mx_c Wr v)
    linarith
  have hD2 : ‖fderiv ℝ (fun y => √(mx_c Wr y)) v‖ ≤ |Ks| * mx_c Wr v := by
    have h := hKs Wr v 1 hWr (by norm_num)
    rw [norm_iteratedFDeriv_one] at h
    have e : √(mx_c Wr v) ^ (1 + 1) = mx_c Wr v := by
      rw [show (1:ℕ) + 1 = 2 from rfl, pow_two, hsq]
    rw [e] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self Ks) hc.le
    linarith
  have hfd := fderiv_mul (hsc.differentiable (by simp) v) (hg.differentiable (by simp) v)
  have hfun : (fun y => √(mx_c Wr y) * (mx_chi W y * mx_Gam vs W M y)) =
      (fun y => √(mx_c Wr y)) * (fun y => mx_chi W y * mx_Gam vs W M y) := rfl
  rw [hfun, hfd]
  change ‖√(mx_c Wr v) * fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v K +
      mx_chi W v * mx_Gam vs W M v * fderiv ℝ (fun y => √(mx_c Wr y)) v K‖ ≤ _
  have hA : |fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v K| ≤
      ‖fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v‖ * ‖K‖ := by
    rw [← Real.norm_eq_abs]; exact (fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v).le_opNorm K
  have hB : |fderiv ℝ (fun y => √(mx_c Wr y)) v K| ≤
      ‖fderiv ℝ (fun y => √(mx_c Wr y)) v‖ * ‖K‖ := by
    rw [← Real.norm_eq_abs]; exact (fderiv ℝ (fun y => √(mx_c Wr y)) v).le_opNorm K
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hsn]
  have t1 : √(mx_c Wr v) * |fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v K| ≤
      |Cg| * mx_Gam vs W M v * mx_c Wr v * ‖K‖ := by
    calc √(mx_c Wr v) * |fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v K|
        ≤ √(mx_c Wr v) * (‖fderiv ℝ (fun y => mx_chi W y * mx_Gam vs W M y) v‖ * ‖K‖) :=
          mul_le_mul_of_nonneg_left hA hsn
      _ ≤ √(mx_c Wr v) * ((|Cg| * mx_Gam vs W M v * ‖v‖ * mx_c Wr v) * ‖K‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD1' (norm_nonneg _)) hsn
      _ = |Cg| * mx_Gam vs W M v * mx_c Wr v * ‖K‖ * (√(mx_c Wr v) * ‖v‖) := by ring
      _ ≤ |Cg| * mx_Gam vs W M v * mx_c Wr v * ‖K‖ * 1 :=
          mul_le_mul_of_nonneg_left hsv (by positivity)
      _ = |Cg| * mx_Gam vs W M v * mx_c Wr v * ‖K‖ := mul_one _
  have t2 : |mx_chi W v * mx_Gam vs W M v| * |fderiv ℝ (fun y => √(mx_c Wr y)) v K| ≤
      mx_Gam vs W M v * (|Ks| * mx_c Wr v * ‖K‖) :=
    mul_le_mul hgv (hB.trans (mul_le_mul_of_nonneg_right hD2 (norm_nonneg _))) (abs_nonneg _) hΓn
  nlinarith [t1, t2]

end ChaosF.Proofs
