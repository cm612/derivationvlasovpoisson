module
public import RepulsiveChaos.Blocks.ImpulseDefs

/-! Size and derivative bounds for `radialLog` and `velocityJ` (MI1, MI2). -/

@[expose] public section
namespace RepulsiveChaos
open Set Classical

lemma rlogCoef_mul_add_le (ε a : ℝ) (hε : 0 < ε) (ha : 0 ≤ a) :
    rlogCoef ε a * (ε + a) ≤ 2 + 2 * Real.log (1 + a/ε) := by
  have hb := rlogCoef_bounds ε hε a ha
  have hc0 : 0 ≤ rlogCoef ε a := le_trans (div_nonneg zero_le_one (by linarith)) hb.1
  have hm := rlogCoef_mul ε a
  rcases le_total a ε with h | h
  · have h1 : rlogCoef ε a * (ε + a) ≤ ε⁻¹ * (ε + a) :=
      mul_le_mul_of_nonneg_right hb.2 (by linarith)
    have e : ε⁻¹ * (ε + a) = 1 + a/ε := by field_simp
    have h2 : a/ε ≤ 1 := (div_le_one hε).2 h
    have hlog : 0 ≤ Real.log (1 + a/ε) := Real.log_nonneg (by linarith [div_nonneg ha hε.le])
    linarith
  · have h1 : rlogCoef ε a * (ε + a) ≤ rlogCoef ε a * (2 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have h2 : rlogCoef ε a * (2 * a) = 2 * Real.log (1 + a/ε) := by
      rw [← hm]; ring
    linarith

lemma fderiv_rlog_opNorm_le (ε : ℝ) (hε : 0 < ε) (x : Pos) :
    ‖fderiv ℝ (radialLog ε) x‖ ≤ 2 * rlogCoef ε ‖x‖ := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hb := rlogCoef_bounds ε hε ‖x‖ hx0
  have hc0 : 0 ≤ rlogCoef ε ‖x‖ := le_trans (div_nonneg zero_le_one (by linarith)) hb.1
  by_cases hx : x = 0
  · subst hx
    rw [(rlog_hasFDerivAt_zero ε hε).fderiv, norm_zero]
    have h0 : rlogCoef ε 0 = ε⁻¹ := by simp [rlogCoef]
    rw [h0]
    refine ContinuousLinearMap.opNorm_le_bound _ (by have := inv_pos.2 hε; linarith) (fun w => ?_)
    show ‖ε⁻¹ • w‖ ≤ 2 * ε⁻¹ * ‖w‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε)]
    have := mul_nonneg (inv_nonneg.2 hε.le) (norm_nonneg w)
    linarith
  · have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun w => ?_)
    rw [fderiv_rlog_apply_ne ε hε x hx w]
    set c := rlogCoef ε ‖x‖ with hcdef
    set κ := ((1/(ε+‖x‖) - c)/‖x‖) * ‖x‖⁻¹ with hκ
    clear_value κ c
    have hk : κ * ‖x‖^2 = 1/(ε+‖x‖) - c := by
      rw [hκ]; field_simp
    have hd : 1/(ε+‖x‖) - c ≤ 0 := by linarith [hb.1]
    have hκa : |κ| * ‖x‖^2 ≤ c := by
      have : |κ| * ‖x‖^2 = |κ * ‖x‖^2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
      rw [this, hk, abs_of_nonpos hd]
      linarith [hb.1, div_nonneg zero_le_one (by linarith : (0:ℝ) ≤ ε + ‖x‖)]
    have hκ0 : 0 ≤ |κ| := abs_nonneg _
    have h1 : ‖(κ * inner ℝ x w) • x‖ ≤ |κ| * ‖x‖^2 * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hI := abs_real_inner_le_norm x w
      calc |κ| * |inner ℝ x w| * ‖x‖ ≤ |κ| * (‖x‖ * ‖w‖) * ‖x‖ := by gcongr
        _ = |κ| * ‖x‖^2 * ‖w‖ := by ring
    have h2 : ‖c • w‖ = c * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    calc ‖c • w + (κ * inner ℝ x w) • x‖ ≤ ‖c • w‖ + ‖(κ * inner ℝ x w) • x‖ := norm_add_le _ _
      _ ≤ c * ‖w‖ + |κ| * ‖x‖^2 * ‖w‖ := by linarith
      _ ≤ c * ‖w‖ + c * ‖w‖ := by
        have := norm_nonneg w
        nlinarith
      _ = 2 * c * ‖w‖ := by ring

theorem radialLog_size_14 (A : ℝ) (ε : ℝ) (x : Pos) (hε : 0 < ε) (h1 : 1 ≤ ε⁻¹) (hA : ε⁻¹ ≤ A)
    (hx : ‖x‖ ≤ A) :
    ‖radialLog ε x‖ ≤ 14*Real.log (2+A) ∧ ‖fderiv ℝ (radialLog ε) x‖ ≤ 14*Real.log (2+A)/(ε+‖x‖) := by
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hA0 : 0 ≤ A := le_trans hx0 hx
  have hL2 : Real.log 2 ≤ Real.log (2+A) := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hL : 2 ≤ 3 * Real.log (2+A) := by linarith
  have hlogle : Real.log (1 + ‖x‖/ε) ≤ 2 * Real.log (2+A) := by
    have hq : ‖x‖/ε ≤ A*A := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hx (by linarith) (inv_nonneg.2 hε.le) hA0
    have h2 : 1 + ‖x‖/ε ≤ (2+A)^2 := by nlinarith
    have h3 : Real.log (1+‖x‖/ε) ≤ Real.log ((2+A)^2) :=
      Real.log_le_log (by linarith [div_nonneg hx0 hε.le]) h2
    rw [Real.log_pow] at h3
    norm_num at h3
    linarith
  have hc0 : 0 ≤ rlogCoef ε ‖x‖ :=
    le_trans (div_nonneg zero_le_one (by linarith)) (rlogCoef_bounds ε hε ‖x‖ hx0).1
  constructor
  · rw [rlog_eq_coef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    have hm := rlogCoef_mul ε ‖x‖
    have : rlogCoef ε ‖x‖ * ‖x‖ ≤ 2 * Real.log (2+A) := by rw [hm]; exact hlogle
    nlinarith
  · have hop := fderiv_rlog_opNorm_le ε hε x
    have hcb := rlogCoef_mul_add_le ε ‖x‖ hε hx0
    have hpos : 0 < ε + ‖x‖ := by linarith
    rw [le_div_iff₀ hpos]
    have hfin : 2 * (rlogCoef ε ‖x‖ * (ε + ‖x‖)) ≤ 14 * Real.log (2+A) := by
      linarith [hcb, hlogle]
    calc ‖fderiv ℝ (radialLog ε) x‖ * (ε + ‖x‖)
        ≤ (2 * rlogCoef ε ‖x‖) * (ε + ‖x‖) := mul_le_mul_of_nonneg_right hop hpos.le
      _ = 2 * (rlogCoef ε ‖x‖ * (ε + ‖x‖)) := by ring
      _ ≤ 14 * Real.log (2+A) := hfin

lemma velocityJ_norm_le (W : ℝ) (hW : 0 < W) (v : Pos) : ‖velocityJ W v‖ ≤ 1/(2*W) := by
  have hP : 0 < W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW 2]
  unfold velocityJ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hP), inv_mul_eq_div,
    div_le_div_iff₀ hP (by linarith)]
  nlinarith [sq_nonneg (W - ‖v‖), norm_nonneg v]

lemma velocityJ_fderiv_opNorm_le (W : ℝ) (hW : 0 < W) (v : Pos) :
    ‖fderiv ℝ (velocityJ W) v‖ ≤ 3/W^2 := by
  have hP : 0 < W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW 2]
  have hPW : W^2 ≤ W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖]
  have hvP : ‖v‖^2 ≤ W^2 + ‖v‖^2 := by nlinarith [pow_pos hW 2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun h => ?_)
  rw [velocityJ_fderiv W hW v h]
  set P := W^2 + ‖v‖^2 with hPdef
  have hin : |2 * inner ℝ v h / P^2| ≤ 2 * ‖v‖ * ‖h‖ / P^2 := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos (by positivity : (0:ℝ) < P^2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [abs_real_inner_le_norm v h, norm_nonneg v, norm_nonneg h]
  have hP1 : P⁻¹ ≤ 1/W^2 := by
    rw [one_div]; exact inv_anti₀ (pow_pos hW 2) hPW
  have hq : ‖v‖^2 / P ≤ 1 := (div_le_one hP).2 hvP
  have hq2 : 2 * ‖v‖ * ‖h‖ / P^2 * ‖v‖ ≤ 2 * ‖h‖ / W^2 := by
    have e : 2 * ‖v‖ * ‖h‖ / P^2 * ‖v‖ = 2 * (‖v‖^2 / P) * P⁻¹ * ‖h‖ := by
      field_simp
    rw [e]
    have h1 : 2 * (‖v‖^2 / P) * P⁻¹ ≤ 2 * 1 * (1/W^2) := by
      apply mul_le_mul (by linarith) (by linarith [hP1]) (by positivity) (by norm_num)
    have h2 : 2 * (‖v‖^2 / P) * P⁻¹ * ‖h‖ ≤ 2 * 1 * (1/W^2) * ‖h‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    calc 2 * (‖v‖^2 / P) * P⁻¹ * ‖h‖ ≤ 2 * 1 * (1/W^2) * ‖h‖ := h2
      _ = 2 * ‖h‖ / W^2 := by ring
  have hterm1 : P⁻¹ * ‖h‖ ≤ 1/W^2 * ‖h‖ := mul_le_mul_of_nonneg_right hP1 (norm_nonneg h)
  calc ‖P⁻¹ • h - (2 * inner ℝ v h / P^2) • v‖
      ≤ ‖P⁻¹ • h‖ + ‖(2 * inner ℝ v h / P^2) • v‖ := norm_sub_le _ _
    _ = P⁻¹ * ‖h‖ + |2 * inner ℝ v h / P^2| * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hP)]
    _ ≤ P⁻¹ * ‖h‖ + (2 * ‖v‖ * ‖h‖ / P^2) * ‖v‖ := by
        have := mul_le_mul_of_nonneg_right hin (norm_nonneg v)
        linarith
    _ ≤ 1/W^2 * ‖h‖ + 2 * ‖h‖ / W^2 := by linarith
    _ = 3/W^2 * ‖h‖ := by ring

lemma velocityJ_contDiff (W : ℝ) (hW : 0 < W) : ContDiff ℝ 2 (velocityJ W) := by
  unfold velocityJ
  have hP : ∀ v : Pos, W^2 + ‖v‖^2 ≠ 0 := fun v =>
    (by nlinarith [sq_nonneg ‖v‖, pow_pos hW 2] : (0:ℝ) < W^2 + ‖v‖^2).ne'
  exact ContDiff.smul (ContDiff.inv (contDiff_const.add (contDiff_norm_sq ℝ)) hP) contDiff_id

lemma velocityJ_second_apply (W : ℝ) (hW : 0 < W) (v k h : Pos) :
    fderiv ℝ (fderiv ℝ (velocityJ W)) v k h =
      (-(2*inner ℝ v k)/(W^2+‖v‖^2)^2) • h
      - ((2*inner ℝ k h*(W^2+‖v‖^2)^2 - 2*inner ℝ v h*(2*(W^2+‖v‖^2)*(2*inner ℝ v k)))/((W^2+‖v‖^2)^2)^2) • v
      - (2*inner ℝ v h/(W^2+‖v‖^2)^2) • k := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (velocityJ W)) v :=
    ((velocityJ_contDiff W hW).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) v
  have hD0 : HasFDerivAt (fderiv ℝ (velocityJ W)) (fderiv ℝ (fderiv ℝ (velocityJ W)) v)
      (v + (0:ℝ) • k) := by
    rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => v + t • k) k 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).smul_const k).const_add v
    rwa [one_smul] at this
  have hcurve := hD0.comp_hasDerivAt (0:ℝ) hline
  have hcurveh := hcurve.clm_apply (hasDerivAt_const (0:ℝ) h)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = W^2 + ‖v‖^2 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = inner ℝ v k := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = ‖k‖^2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ c : ℝ, c = inner ℝ v h := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ c : ℝ, c = inner ℝ k h := ⟨_, rfl⟩
  rw [← hQ, ← hc1, ← hα, ← hβ]
  have hQpos : 0 < Q := by rw [hQ]; nlinarith [sq_nonneg ‖v‖, pow_pos hW 2]
  have hPt : ∀ t : ℝ, W^2 + ‖v + t•k‖^2 = Q + 2*c1*t + c2*t^2 := by
    intro t
    rw [hQ, hc1, hc2, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hIt : ∀ t : ℝ, inner ℝ (v + t•k) h = α + t*β := by
    intro t
    rw [inner_add_left, real_inner_smul_left, hα, hβ]
  have hfun : (fun t : ℝ => ((fderiv ℝ (velocityJ W) ∘ fun t => v + t • k) t) h) =
      fun t : ℝ => (Q + 2*c1*t + c2*t^2)⁻¹ • h - (2*(α + t*β)/(Q + 2*c1*t + c2*t^2)^2) • (v + t•k) := by
    funext t
    simp only [Function.comp_apply]
    rw [velocityJ_fderiv W hW (v + t•k) h, hPt t, hIt t]
  have hpoly : HasDerivAt (fun t : ℝ => Q + 2*c1*t + c2*t^2) (2*c1) 0 := by
    have h1 := ((hasDerivAt_id' (0:ℝ)).const_mul (2*c1)).const_add Q
    have h2 := (hasDerivAt_pow 2 (0:ℝ)).const_mul c2
    convert h1.add h2 using 1 <;> simp
  have hA : HasDerivAt (fun t : ℝ => (Q + 2*c1*t + c2*t^2)⁻¹) (-(2*c1)/Q^2) 0 := by
    have := hpoly.inv (by simpa using hQpos.ne')
    convert this using 1 <;> simp
  have hnum : HasDerivAt (fun t : ℝ => 2*(α + t*β)) (2*β) 0 := by
    have := (((hasDerivAt_id' (0:ℝ)).mul_const β).const_add α).const_mul 2
    convert this using 1 <;> simp
  have hden : HasDerivAt (fun t : ℝ => (Q + 2*c1*t + c2*t^2)^2) (2*Q*(2*c1)) 0 := by
    have := hpoly.pow 2
    convert this using 1 <;> simp <;> ring
  have hq : HasDerivAt (fun t : ℝ => 2*(α + t*β)/(Q + 2*c1*t + c2*t^2)^2)
      ((2*β*Q^2 - 2*α*(2*Q*(2*c1)))/(Q^2)^2) 0 := by
    have := hnum.div hden (by simpa using pow_ne_zero 2 hQpos.ne')
    convert this using 1 <;> simp <;> ring
  have hR := (hA.smul_const h).sub (hq.smul hline)
  rw [hfun] at hcurveh
  simp only [Function.comp_apply, zero_smul, ContinuousLinearMap.map_zero, add_zero] at hcurveh
  refine (hcurveh.unique hR).trans ?_
  norm_num
  module

lemma abs_div_le_of (x a Q : ℝ) (hQ : 0 < Q) (h : |x| ≤ a) : |x/Q| ≤ a/Q := by
  rw [abs_div, abs_of_pos hQ]
  exact div_le_div_of_nonneg_right h hQ.le

lemma velocityJ_second_opNorm_le (W : ℝ) (hW : 0 < W) (v : Pos) :
    ‖fderiv ℝ (fderiv ℝ (velocityJ W)) v‖ ≤ 4/W^3 := by
  have hM0 : 0 ≤ 4/W^3 := div_nonneg (by norm_num) (pow_pos hW 3).le
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 (fun k => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 (norm_nonneg k)) (fun h => ?_)
  rw [velocityJ_second_apply W hW v k h]
  have hQ : 0 < W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖, pow_pos hW 2]
  have hQ1 : W^2 ≤ W^2 + ‖v‖^2 := by nlinarith [sq_nonneg ‖v‖]
  have hQ3 : 2*W*‖v‖ ≤ W^2 + ‖v‖^2 := by nlinarith [sq_nonneg (W - ‖v‖)]
  have hv0 := norm_nonneg v
  have hk0 := norm_nonneg k
  have hh0 := norm_nonneg h
  have hW3 : 0 < W^3 := pow_pos hW 3
  have hQ2 : 0 < (W^2+‖v‖^2)^2 := pow_pos hQ 2
  have hQ3' : 0 < (W^2+‖v‖^2)^3 := pow_pos hQ 3
  have K1 : 2*‖v‖/(W^2+‖v‖^2)^2 ≤ 1/W^3 := by
    rw [div_le_div_iff₀ hQ2 hW3]
    have := mul_le_mul hQ3 hQ1 (by nlinarith) hQ.le
    nlinarith
  have K2 : 8*‖v‖^3/(W^2+‖v‖^2)^3 ≤ 1/W^3 := by
    rw [div_le_div_iff₀ hQ3' hW3]
    have := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hW.le) hv0) hQ3 3
    nlinarith
  -- term 1
  have T1 : ‖(-(2*inner ℝ v k)/(W^2+‖v‖^2)^2) • h‖ ≤ 1/W^3 * ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have e : |-(2*inner ℝ v k)/(W^2+‖v‖^2)^2| ≤ 2*‖v‖/(W^2+‖v‖^2)^2 * ‖k‖ := by
      refine le_trans (abs_div_le_of _ (2*(‖v‖*‖k‖)) _ hQ2 ?_) (le_of_eq (by ring))
      rw [abs_neg, abs_mul, abs_two]
      linarith [abs_real_inner_le_norm v k]
    calc |-(2*inner ℝ v k)/(W^2+‖v‖^2)^2| * ‖h‖ ≤ 2*‖v‖/(W^2+‖v‖^2)^2 * ‖k‖ * ‖h‖ :=
          mul_le_mul_of_nonneg_right e hh0
      _ ≤ 1/W^3 * ‖k‖ * ‖h‖ := by
          apply mul_le_mul_of_nonneg_right _ hh0
          exact mul_le_mul_of_nonneg_right K1 hk0
  -- term 2
  have hqeq : (2*inner ℝ k h*(W^2+‖v‖^2)^2 - 2*inner ℝ v h*(2*(W^2+‖v‖^2)*(2*inner ℝ v k)))/((W^2+‖v‖^2)^2)^2
      = 2*inner ℝ k h/(W^2+‖v‖^2)^2 - 8*inner ℝ v h*inner ℝ v k/(W^2+‖v‖^2)^3 := by
    field_simp
    ring
  have hA : |2*inner ℝ k h/(W^2+‖v‖^2)^2| ≤ 2*(‖k‖*‖h‖)/(W^2+‖v‖^2)^2 :=
    abs_div_le_of _ _ _ hQ2 (by rw [abs_mul, abs_two]; linarith [abs_real_inner_le_norm k h])
  have hB : |8*inner ℝ v h*inner ℝ v k/(W^2+‖v‖^2)^3| ≤ 8*(‖v‖*‖h‖)*(‖v‖*‖k‖)/(W^2+‖v‖^2)^3 :=
    abs_div_le_of _ _ _ hQ3' (by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]
      have := mul_le_mul (abs_real_inner_le_norm v h) (abs_real_inner_le_norm v k)
        (abs_nonneg _) (mul_nonneg hv0 hh0)
      linarith)
  have T2 : ‖((2*inner ℝ k h*(W^2+‖v‖^2)^2 - 2*inner ℝ v h*(2*(W^2+‖v‖^2)*(2*inner ℝ v k)))/((W^2+‖v‖^2)^2)^2) • v‖
      ≤ 2/W^3 * ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, hqeq]
    have habs := le_trans (abs_sub _ _) (add_le_add hA hB)
    calc |2*inner ℝ k h/(W^2+‖v‖^2)^2 - 8*inner ℝ v h*inner ℝ v k/(W^2+‖v‖^2)^3| * ‖v‖
        ≤ (2*(‖k‖*‖h‖)/(W^2+‖v‖^2)^2 + 8*(‖v‖*‖h‖)*(‖v‖*‖k‖)/(W^2+‖v‖^2)^3) * ‖v‖ :=
          mul_le_mul_of_nonneg_right habs hv0
      _ = ‖k‖*‖h‖*(2*‖v‖/(W^2+‖v‖^2)^2 + 8*‖v‖^3/(W^2+‖v‖^2)^3) := by ring
      _ ≤ ‖k‖*‖h‖*(1/W^3 + 1/W^3) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hk0 hh0)
          linarith
      _ = 2/W^3 * ‖k‖ * ‖h‖ := by ring
  -- term 3
  have T3 : ‖(2*inner ℝ v h/(W^2+‖v‖^2)^2) • k‖ ≤ 1/W^3 * ‖h‖ * ‖k‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have e : |2*inner ℝ v h/(W^2+‖v‖^2)^2| ≤ 2*‖v‖/(W^2+‖v‖^2)^2 * ‖h‖ := by
      refine le_trans (abs_div_le_of _ (2*(‖v‖*‖h‖)) _ hQ2 ?_) (le_of_eq (by ring))
      rw [abs_mul, abs_two]
      linarith [abs_real_inner_le_norm v h]
    calc |2*inner ℝ v h/(W^2+‖v‖^2)^2| * ‖k‖ ≤ 2*‖v‖/(W^2+‖v‖^2)^2 * ‖h‖ * ‖k‖ :=
          mul_le_mul_of_nonneg_right e hk0
      _ ≤ 1/W^3 * ‖h‖ * ‖k‖ := by
          apply mul_le_mul_of_nonneg_right _ hk0
          exact mul_le_mul_of_nonneg_right K1 hh0
  have hsum := norm_sub_le
    ((-(2*inner ℝ v k)/(W^2+‖v‖^2)^2) • h - ((2*inner ℝ k h*(W^2+‖v‖^2)^2 - 2*inner ℝ v h*(2*(W^2+‖v‖^2)*(2*inner ℝ v k)))/((W^2+‖v‖^2)^2)^2) • v)
    ((2*inner ℝ v h/(W^2+‖v‖^2)^2) • k)
  have hsum2 := norm_sub_le
    ((-(2*inner ℝ v k)/(W^2+‖v‖^2)^2) • h)
    (((2*inner ℝ k h*(W^2+‖v‖^2)^2 - 2*inner ℝ v h*(2*(W^2+‖v‖^2)*(2*inner ℝ v k)))/((W^2+‖v‖^2)^2)^2) • v)
  have e3 : 1/W^3 * ‖h‖ * ‖k‖ = 1/W^3 * ‖k‖ * ‖h‖ := by ring
  have htot := le_trans hsum (add_le_add hsum2 le_rfl)
  refine le_trans htot ?_
  have hT := add_le_add (add_le_add T1 T2) T3
  refine le_trans hT (le_of_eq ?_)
  ring

/-- (MI1) Size bounds for `radialLog`: `‖radialLog ε x‖ ≤ C log(2+A)` and `‖D radialLog x‖ ≤ C log(2+A)/(ε+‖x‖)`,
for `1 ≤ ε⁻¹ ≤ A`, `‖x‖ ≤ A`. -/
theorem radialLog_size_bounds (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (x : Pos), 0 < ε → 1 ≤ ε⁻¹ → ε⁻¹ ≤ A → ‖x‖ ≤ A →
      ‖radialLog ε x‖ ≤ C*Real.log (2+A) ∧ ‖fderiv ℝ (radialLog ε) x‖ ≤ C*Real.log (2+A)/(ε+‖x‖) :=
  ⟨14, by norm_num, fun ε x hε h1 hA hx => radialLog_size_14 A ε x hε h1 hA hx⟩

/-- (MI2) `J = velocityJ W`: `‖J v‖ ≤ 1/(2W)`, `‖DJ‖ ≤ C/W²`, `‖D²J‖ ≤ C/W³`. -/
theorem velocityJ_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ) (v : Pos), 0 < W →
    ‖velocityJ W v‖ ≤ 1/(2*W) ∧ ‖fderiv ℝ (velocityJ W) v‖ ≤ C/W^2 ∧ ‖fderiv ℝ (fderiv ℝ (velocityJ W)) v‖ ≤ C/W^3 := by
  refine ⟨4, by norm_num, fun W v hW => ⟨velocityJ_norm_le W hW v, ?_, velocityJ_second_opNorm_le W hW v⟩⟩
  have h1 := velocityJ_fderiv_opNorm_le W hW v
  have h2 : (3:ℝ)/W^2 ≤ 4/W^2 := div_le_div_of_nonneg_right (by norm_num) (pow_pos hW 2).le
  linarith

end RepulsiveChaos
