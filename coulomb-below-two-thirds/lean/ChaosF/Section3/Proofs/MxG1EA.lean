module

public import ChaosF.Section3.Proofs.MxG1D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_g1_ftc {F : Pos → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x' d : Pos) :
    F (x' + d) - F x' = ∫ s in (0:ℝ)..(1:ℝ), fderiv ℝ F (x' + s • d) d := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x' + s • d) d s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const d).const_add x'
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => F (x' + s • d))
      (fderiv ℝ F (x' + s • d) d) s := by
    intro s _
    have h1 : HasFDerivAt F (fderiv ℝ F (x' + s • d)) (x' + s • d) :=
      ((hF.differentiable (by simp)) _).hasFDerivAt
    exact h1.comp_hasDerivAt s (hline s)
  have hcont : Continuous (fun s : ℝ => fderiv ℝ F (x' + s • d) d) := by
    have h1 : Continuous (fun s : ℝ => x' + s • d) := by fun_prop
    have h2 : Continuous (fun y : Pos => fderiv ℝ F y) := hF.continuous_fderiv (by simp)
    exact (h2.comp h1).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
  simp

lemma mx_dv_slice {Ψ : Pos × Pos → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (x v K : Pos) :
    fderiv ℝ (fun v' => Ψ (x, v')) v K = fderiv ℝ Ψ (x, v) (0, K) := by
  have h1 : HasFDerivAt (fun v' : Pos => (x, v')) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    hasFDerivAt_prodMk_right x v
  have h2 : HasFDerivAt (fun v' => Ψ (x, v')) ((fderiv ℝ Ψ (x, v)).comp
      (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    (hΨ.differentiable (by simp) (x, v)).hasFDerivAt.comp v h1
  rw [h2.fderiv]
  simp

lemma mx_dx_slice {Ψ : Pos × Pos → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (x v d : Pos) :
    fderiv ℝ (fun x' => Ψ (x', v)) x d = fderiv ℝ Ψ (x, v) (d, 0) := by
  have h1 : HasFDerivAt (fun x' : Pos => (x', v)) (ContinuousLinearMap.inl ℝ Pos Pos) x :=
    hasFDerivAt_prodMk_left x v
  have h2 : HasFDerivAt (fun x' => Ψ (x', v)) ((fderiv ℝ Ψ (x, v)).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)) x :=
    (hΨ.differentiable (by simp) (x, v)).hasFDerivAt.comp x h1
  rw [h2.fderiv]
  simp

lemma mx_mixed_symm {Ψ : Pos × Pos → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (x v d K : Pos) :
    fderiv ℝ (fun x' => fderiv ℝ (fun v' => Ψ (x', v')) v K) x d =
      fderiv ℝ (fun v' => fderiv ℝ (fun x' => Ψ (x', v')) x d) v K := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ) := hΨ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hFd : ∀ q : Pos × Pos, HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) q) q :=
    fun q => ((hF.differentiable (by simp)) q).hasFDerivAt
  have e1 : (fun x' => fderiv ℝ (fun v' => Ψ (x', v')) v K) =
      fun x' => fderiv ℝ Ψ (x', v) (0, K) :=
    funext fun x' => mx_dv_slice hΨ x' v K
  have e2 : (fun v' => fderiv ℝ (fun x' => Ψ (x', v')) x d) =
      fun v' => fderiv ℝ Ψ (x, v') (d, 0) :=
    funext fun v' => mx_dx_slice hΨ x v' d
  have L1 : fderiv ℝ (fun x' => fderiv ℝ Ψ (x', v) (0, K)) x d =
      fderiv ℝ (fderiv ℝ Ψ) (x, v) (d, 0) (0, K) := by
    have h1 : HasFDerivAt (fun x' : Pos => (x', v)) (ContinuousLinearMap.inl ℝ Pos Pos) x :=
      hasFDerivAt_prodMk_left x v
    have h2 : HasFDerivAt (fun x' : Pos => fderiv ℝ Ψ (x', v))
        ((fderiv ℝ (fderiv ℝ Ψ) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x :=
      (hFd (x, v)).comp x h1
    have h3 := h2.clm_apply (hasFDerivAt_const ((0:Pos), K) x)
    rw [h3.fderiv]
    simp
  have L2 : fderiv ℝ (fun v' => fderiv ℝ Ψ (x, v') (d, 0)) v K =
      fderiv ℝ (fderiv ℝ Ψ) (x, v) (0, K) (d, 0) := by
    have h1 : HasFDerivAt (fun v' : Pos => (x, v')) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
      hasFDerivAt_prodMk_right x v
    have h2 : HasFDerivAt (fun v' : Pos => fderiv ℝ Ψ (x, v') )
        ((fderiv ℝ (fderiv ℝ Ψ) (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
      (hFd (x, v)).comp v h1
    have h3 := h2.clm_apply (hasFDerivAt_const ((d, 0) : Pos × Pos) v)
    rw [h3.fderiv]
    simp
  rw [e1, e2, L1, L2]
  have hCA : ContDiffAt ℝ (⊤ : ℕ∞) Ψ (x, v) := hΨ.contDiffAt
  have hsym : IsSymmSndFDerivAt ℝ Ψ (x, v) :=
    hCA.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  exact hsym _ _

lemma mx_g1_ind_int (x' d : Pos) (r : ℝ) :
    IntervalIntegrable (fun s : ℝ => if ‖x' + s • d‖ ≤ r then (1:ℝ) else 0) volume (0:ℝ) (1:ℝ) := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ ?_
  · exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  · refine ae_of_all _ fun s => ?_
    simp only
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num

lemma mx_ind_le (r₁ r₂ : ℝ) :
    (if r₁ ≤ r₂ ∧ r₂ ≤ 2 * r₁ then (1:ℝ) else 0) ≤ (if r₂ ≤ 2 * r₁ then (1:ℝ) else 0) := by
  split_ifs with h1 h2 <;> first | exact absurd h1.2 h2 | norm_num

lemma mx_log16 {hh ε ρ : ℝ} (hh0 : 0 < hh) (hε : 0 < ε) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 16 * hh) :
    1 + Real.log (1 + ρ / ε) ≤ 2 * (1 + Real.log (1 + 8 * hh / ε)) := by
  have hL8 := mx_log_nonneg hε (ρ := 8 * hh) (by positivity)
  have h1 : Real.log (1 + ρ / ε) ≤ Real.log (1 + 16 * hh / ε) :=
    Real.log_le_log (by have := div_nonneg hρ0 hε.le; linarith)
      (by have := div_le_div_of_nonneg_right hρ hε.le; linarith)
  have h2 : 1 + 16 * hh / ε ≤ 2 * (1 + 8 * hh / ε) := by
    have : 16 * hh / ε = 2 * (8 * hh / ε) := by ring
    linarith
  have h3 : Real.log (1 + 16 * hh / ε) ≤ Real.log 2 + Real.log (1 + 8 * hh / ε) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) h2
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith
  linarith

lemma mx_G_le_Lg {hh ε : ℝ} (hh0 : 0 < hh) (hε : 0 < ε) (x : Pos) (hx : ‖x‖ ≤ 8 * hh) :
    ‖mx_G ε x‖ ≤ 1 + Real.log (1 + 8 * hh / ε) :=
  (mx_G_norm hε x).trans (mx_log_le hε (a := 8 * hh) (by positivity) (by positivity)
    ((mx_rho_le hε x).trans (by linarith)))

lemma mx_G_diff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {hh ε : ℝ}, 0 < hh → 0 < ε → ∀ x x' : Pos,
    ‖x‖ + ‖x'‖ ≤ 16 * hh →
    ‖mx_G ε x - mx_G ε x'‖ ≤ C * (1 + Real.log (1 + 8 * hh / ε)) * ‖x - x'‖ / (ε + ‖x‖) := by
  obtain ⟨C, hC⟩ := mx_G_diff
  refine ⟨2 * |C|, by positivity, fun {hh ε} hh0 hε x x' hρ => ?_⟩
  have hd := hC ε hε x x'
  have hL := mx_log16 hh0 hε (ρ := ‖x‖ + ‖x'‖) (by positivity) hρ
  have hl0 : 0 ≤ 1 + Real.log (1 + (‖x‖ + ‖x'‖) / ε) := by
    have := mx_log_nonneg hε (ρ := ‖x‖ + ‖x'‖) (by positivity)
    linarith
  calc ‖mx_G ε x - mx_G ε x'‖
      ≤ C * (1 + Real.log (1 + (‖x‖ + ‖x'‖) / ε)) * ‖x - x'‖ / (ε + ‖x‖) := hd
    _ ≤ |C| * (2 * (1 + Real.log (1 + 8 * hh / ε))) * ‖x - x'‖ / (ε + ‖x‖) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul (le_abs_self C) hL hl0 (abs_nonneg C)
    _ = 2 * |C| * (1 + Real.log (1 + 8 * hh / ε)) * ‖x - x'‖ / (ε + ‖x‖) := by ring

noncomputable def mx_Tq (hh A0 bb W ε : ℝ) (x x' v : Pos) : ℝ :=
  ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) +
    mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) +
    mx_c W v / mx_pw hh A0 bb W v *
      ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)

lemma mx_c_mul_sq_le {W : ℝ} (hW : 0 < W) (v : Pos) : mx_c W v * ‖v‖ ^ 2 ≤ 1 := by
  unfold mx_c
  have hpos : 0 < W ^ 2 + ‖v‖ ^ 2 := by positivity
  rw [← div_eq_inv_mul, div_le_one hpos]
  nlinarith [sq_nonneg W]

lemma mx_om_diff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (hh A0 bb W : ℝ) (x x' v : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 →
    0 < bb → 0 < hh →
    |mx_om hh A0 bb W x v - mx_om hh A0 bb W x' v| ≤
      C * ‖x - x'‖ / mx_pw hh A0 bb W v *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
  obtain ⟨C, hC⟩ := mx_om_dx_bound
  refine ⟨|C|, abs_nonneg C, fun hh A0 bb W x x' v hW hW1 hA hb hh0 => ?_⟩
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => mx_om hh A0 bb W y v) :=
    mx_h_contDiff.comp ((contDiff_norm_sq ℝ).mul contDiff_const)
  have hx : x' + (x - x') = x := by abel
  have hftc := mx_g1_ftc hΦ x' (x - x')
  rw [hx] at hftc
  have hp : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hpt : ∀ s : ℝ, ‖fderiv ℝ (fun y : Pos => mx_om hh A0 bb W y v) (x' + s • (x - x')) (x - x')‖
      ≤ |C| * ‖x - x'‖ / mx_pw hh A0 bb W v *
        (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
    intro s
    rw [Real.norm_eq_abs]
    refine (hC hh A0 bb W (x' + s • (x - x')) (x - x') v hW hW1 hA hb hh0).trans ?_
    have hi := mx_ind_le (mx_pw hh A0 bb W v) ‖x' + s • (x - x')‖
    have h0 : 0 ≤ ‖x - x'‖ / mx_pw hh A0 bb W v := by positivity
    have e1 : C * ‖x - x'‖ / mx_pw hh A0 bb W v = C * (‖x - x'‖ / mx_pw hh A0 bb W v) := by ring
    have e2 : |C| * ‖x - x'‖ / mx_pw hh A0 bb W v = |C| * (‖x - x'‖ / mx_pw hh A0 bb W v) := by ring
    rw [e2]
    have hC' : C * (‖x - x'‖ / mx_pw hh A0 bb W v) ≤ |C| * (‖x - x'‖ / mx_pw hh A0 bb W v) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) h0
    rw [e1] at *
    have hn : (0:ℝ) ≤ (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
      split_ifs <;> norm_num
    calc C * (‖x - x'‖ / mx_pw hh A0 bb W v) *
          (if mx_pw hh A0 bb W v ≤ ‖x' + s • (x - x')‖ ∧ ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)
        ≤ |C| * (‖x - x'‖ / mx_pw hh A0 bb W v) *
          (if mx_pw hh A0 bb W v ≤ ‖x' + s • (x - x')‖ ∧ ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
          apply mul_le_mul_of_nonneg_right hC'
          split_ifs <;> norm_num
      _ ≤ |C| * (‖x - x'‖ / mx_pw hh A0 bb W v) * (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
  have hbound := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ (fun s _ => hpt s))
    ((mx_g1_ind_int x' (x - x') (2 * mx_pw hh A0 bb W v)).const_mul (|C| * ‖x - x'‖ / mx_pw hh A0 bb W v))
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hbound
  rw [hftc]
  exact hbound

lemma mx_E_norm (vs W : ℝ) (M : ℕ) (v : Pos) (hW : 0 < W) (hvs : 0 ≤ vs) :
    ‖mx_E vs W M v‖ = mx_Gam vs W M v * mx_c W v * ‖v‖ := by
  have hEv : mx_E vs W M v = (mx_Gam vs W M v * mx_c W v) • v :=
    congrFun (mx_E_eq_smul vs W M) v
  have hc : 0 ≤ mx_c W v := by unfold mx_c; positivity
  rw [hEv, norm_smul, Real.norm_of_nonneg (mul_nonneg (mx_Gam_pos hW hvs M v).le hc)]

lemma mx_gs_fderiv_v (vs W : ℝ) (M : ℕ) (hh A0 bb ε s2 : ℝ) (hW : 0 < W) (hW1 : W ≤ 1)
    (hvs : 0 ≤ vs) (hA : 0 ≤ A0) (hb : 0 < bb) (hh0 : 0 < hh) (x v K : Pos) :
    fderiv ℝ (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') v K =
      s2 * (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v K * inner ℝ (mx_G ε x) (mx_E vs W M v) +
        mx_om hh A0 bb W x v * inner ℝ (mx_G ε x) (fderiv ℝ (mx_E vs W M) v K)) := by
  obtain ⟨Kq, hKq⟩ := mx_q_sym
  have hq : ContDiff ℝ (⊤ : ℕ∞) (mx_q hh A0 bb W) := (hKq hh A0 bb W hW hW1 hA hb hh0).2.1
  obtain ⟨Cf, hCf⟩ := mx_Ef_sym M
  have hEc : ContDiff ℝ (⊤ : ℕ∞) (mx_E vs W M) := by
    rw [mx_E_eq_smul]
    exact (hCf vs W hW hvs).2.1.smul contDiff_id
  have hOm : ContDiff ℝ (⊤ : ℕ∞) (fun v' => mx_om hh A0 bb W x v') :=
    mx_h_contDiff.comp (contDiff_const.mul hq)
  have hO : HasFDerivAt (fun v' => mx_om hh A0 bb W x v')
      (fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v) v :=
    ((hOm.differentiable (by simp)) v).hasFDerivAt
  have hEd : HasFDerivAt (mx_E vs W M) (fderiv ℝ (mx_E vs W M) v) v :=
    ((hEc.differentiable (by simp)) v).hasFDerivAt
  have hI : HasFDerivAt (fun v' => inner ℝ (mx_G ε x) (mx_E vs W M v'))
      ((innerSL ℝ (mx_G ε x)).comp (fderiv ℝ (mx_E vs W M) v)) v := by
    have h := (innerSL ℝ (mx_G ε x)).hasFDerivAt.comp v hEd
    convert h using 1
    funext v'
    simp
  have hfun : (fun v' => mx_gs vs W M hh A0 bb ε s2 x v') =
      fun v' => s2 * (mx_om hh A0 bb W x v' * inner ℝ (mx_G ε x) (mx_E vs W M v')) := by
    funext v'
    unfold mx_gs
    ring
  have hP : HasFDerivAt (fun v' => s2 * (mx_om hh A0 bb W x v' * inner ℝ (mx_G ε x) (mx_E vs W M v')))
      _ v := (hO.mul hI).const_mul s2
  rw [hfun, hP.fderiv]
  simp [innerSL_apply_apply]
  ring

lemma mx_b_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (hh A0 bb W : ℝ) (y v K : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 →
    0 < bb → 0 < hh →
    |fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v K| ≤
      C * √(mx_c W v) * ‖K‖ * (if ‖y‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
  obtain ⟨C, hC⟩ := mx_om_bound
  refine ⟨|C|, abs_nonneg C, fun hh A0 bb W y v K hW hW1 hA hb hh0 => ?_⟩
  have h := hC hh A0 bb W y v hW hW1 hA hb hh0 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h
  have h1 : |fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v K| ≤
      ‖fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v‖ * ‖K‖ := by
    rw [← Real.norm_eq_abs]
    exact (fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v).le_opNorm K
  have hs : 0 ≤ √(mx_c W v) := Real.sqrt_nonneg _
  have hind : (0:ℝ) ≤ (if ‖y‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
    split_ifs <;> norm_num
  calc _ ≤ ‖fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v‖ * ‖K‖ := h1
    _ ≤ (C * √(mx_c W v) ^ 1 * (if ‖y‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) * ‖K‖ :=
        mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = C * (√(mx_c W v) * ‖K‖ * (if ‖y‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) := by ring
    _ ≤ |C| * (√(mx_c W v) * ‖K‖ * (if ‖y‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (mul_nonneg hs (norm_nonneg _)) hind)
    _ = |C| * √(mx_c W v) * ‖K‖ * (if ‖y‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by ring

lemma mx_b_zero (hh A0 bb W : ℝ) (y v K : Pos) (hW : 0 < W) (hW1 : W ≤ 1) (hA : 0 ≤ A0)
    (hb : 0 < bb) (hh0 : 0 < hh) (hlt : ‖y‖ < mx_pw hh A0 bb W v) :
    fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v K = 0 := by
  have h := mx_om_zero_of_lt hh A0 bb W y v hW hW1 hA hb hh0 hlt 1 le_rfl (by norm_num)
  have h2 : ‖fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v‖ = 0 := by
    rw [← norm_iteratedFDeriv_one, h, norm_zero]
  rw [norm_eq_zero.1 h2]
  simp

lemma mx_b_diff : ∃ C : ℝ, 0 ≤ C ∧ ∀ (hh A0 bb W : ℝ) (x x' v K : Pos), 0 < W → W ≤ 1 → 0 ≤ A0 →
    0 < bb → 0 < hh →
    |fderiv ℝ (fun v' => mx_om hh A0 bb W x v') v K - fderiv ℝ (fun v' => mx_om hh A0 bb W x' v') v K| ≤
      C * ‖x - x'‖ * √(mx_c W v) * ‖K‖ / mx_pw hh A0 bb W v *
        ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
  obtain ⟨C, hC⟩ := mx_om_dv_dx_bound
  refine ⟨|C|, abs_nonneg C, fun hh A0 bb W x x' v K hW hW1 hA hb hh0 => ?_⟩
  have hp : 0 < mx_pw hh A0 bb W v := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  obtain ⟨Kq, hKq⟩ := mx_q_sym
  have hq : ContDiff ℝ (⊤ : ℕ∞) (mx_q hh A0 bb W) := (hKq hh A0 bb W hW hW1 hA hb hh0).2.1
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => ‖p.1‖ ^ 2 * mx_q hh A0 bb W p.2) :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).mul (hq.comp contDiff_snd)
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => mx_om hh A0 bb W p.1 p.2) :=
    mx_h_contDiff.comp hn
  have hΨd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fun p : Pos × Pos => mx_om hh A0 bb W p.1 p.2)) :=
    hΨ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v K) := by
    have e : (fun y : Pos => fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v K) =
        fun y => fderiv ℝ (fun p : Pos × Pos => mx_om hh A0 bb W p.1 p.2) (y, v) (0, K) :=
      funext fun y => mx_dv_slice hΨ y v K
    rw [e]
    exact (hΨd.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hx : x' + (x - x') = x := by abel
  have hftc := mx_g1_ftc hF x' (x - x')
  rw [hx] at hftc
  have hpt : ∀ s : ℝ, ‖fderiv ℝ (fun y : Pos => fderiv ℝ (fun v' => mx_om hh A0 bb W y v') v K)
      (x' + s • (x - x')) (x - x')‖ ≤ |C| * ‖x - x'‖ * √(mx_c W v) * ‖K‖ / mx_pw hh A0 bb W v *
        (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
    intro s
    have hsym := mx_mixed_symm hΨ (x' + s • (x - x')) v (x - x') K
    simp only at hsym
    rw [hsym]
    have hb1 : ‖fderiv ℝ (fun v' => fderiv ℝ (fun x' => mx_om hh A0 bb W x' v') (x' + s • (x - x'))
        (x - x')) v K‖ ≤ ‖fderiv ℝ (fun v' => fderiv ℝ (fun x' => mx_om hh A0 bb W x' v')
          (x' + s • (x - x')) (x - x')) v‖ * ‖K‖ :=
      (fderiv ℝ (fun v' => fderiv ℝ (fun x' => mx_om hh A0 bb W x' v') (x' + s • (x - x'))
        (x - x')) v).le_opNorm K
    have hw := hC hh A0 bb W (x' + s • (x - x')) (x - x') v hW hW1 hA hb hh0 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at hw
    have hind := mx_ind_le (mx_pw hh A0 bb W v) ‖x' + s • (x - x')‖
    have hind0 : (0:ℝ) ≤ (if mx_pw hh A0 bb W v ≤ ‖x' + s • (x - x')‖ ∧
        ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
      split_ifs <;> norm_num
    have hA0 : 0 ≤ ‖x - x'‖ * √(mx_c W v) * ‖K‖ / mx_pw hh A0 bb W v :=
      div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)) hp.le
    refine hb1.trans ?_
    calc _ ≤ (C * ‖x - x'‖ / mx_pw hh A0 bb W v * √(mx_c W v) ^ 1 *
            (if mx_pw hh A0 bb W v ≤ ‖x' + s • (x - x')‖ ∧
              ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0)) * ‖K‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = C * (‖x - x'‖ * √(mx_c W v) * ‖K‖ / mx_pw hh A0 bb W v) *
            (if mx_pw hh A0 bb W v ≤ ‖x' + s • (x - x')‖ ∧
              ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by ring
      _ ≤ |C| * (‖x - x'‖ * √(mx_c W v) * ‖K‖ / mx_pw hh A0 bb W v) *
            (if mx_pw hh A0 bb W v ≤ ‖x' + s • (x - x')‖ ∧
              ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hA0) hind0
      _ ≤ |C| * (‖x - x'‖ * √(mx_c W v) * ‖K‖ / mx_pw hh A0 bb W v) *
            (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hind (mul_nonneg (abs_nonneg _) hA0)
      _ = _ := by ring
  have hint := (mx_g1_ind_int x' (x - x') (2 * mx_pw hh A0 bb W v)).const_mul
    (|C| * ‖x - x'‖ * √(mx_c W v) * ‖K‖ / mx_pw hh A0 bb W v)
  have hbound := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ fun s _ => hpt s) hint
  rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hbound
  rw [hftc]
  exact hbound

end ChaosF.Proofs
