module

public import ChaosF.Section3.Proofs.MxLineB

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

lemma mx_lc_sig_hasFDerivAt (v x : Pos) :
    HasFDerivAt (fun x' : Pos => mx_sig x' v) (innerSL ℝ (mx_N v)) x := by
  have e : (fun x' : Pos => mx_sig x' v) = fun x' => innerSL ℝ (mx_N v) x' := by
    funext x'
    simp [mx_sig, real_inner_comm]
  rw [e]
  exact (innerSL ℝ (mx_N v)).hasFDerivAt

lemma mx_lc_sig_apply (v y : Pos) : innerSL ℝ (mx_N v) y = mx_sig y v := by
  simp [mx_sig, real_inner_comm]

lemma mx_lc_p_hasFDerivAt (v x : Pos) :
    HasFDerivAt (fun x' : Pos => mx_p x' v)
      (ContinuousLinearMap.id ℝ Pos - (innerSL ℝ (mx_N v)).smulRight (mx_N v)) x :=
  (hasFDerivAt_id x).sub ((mx_lc_sig_hasFDerivAt v x).smul_const (mx_N v))

lemma mx_lc_p_apply (v y : Pos) :
    (ContinuousLinearMap.id ℝ Pos - (innerSL ℝ (mx_N v)).smulRight (mx_N v)) y = mx_p y v := by
  simp [mx_p, mx_lc_sig_apply]

lemma mx_lc_sigdiv_hasFDerivAt (v x : Pos) (c : ℝ) :
    HasFDerivAt (fun x' : Pos => mx_sig x' v / c) (c⁻¹ • innerSL ℝ (mx_N v)) x := by
  have h := (mx_lc_sig_hasFDerivAt v x).const_mul c⁻¹
  simpa only [div_eq_inv_mul] using h

lemma mx_lc_t1_hasDerivAt (s : ℝ) : HasDerivAt mx_t1 (deriv mx_t1 s) s :=
  ((mx_t1_contDiff.differentiable (by simp)) s).hasDerivAt

lemma mx_lc_t2_hasDerivAt (s : ℝ) : HasDerivAt mx_t2 (deriv mx_t2 s) s :=
  ((mx_t2_contDiff.differentiable (by simp)) s).hasDerivAt

lemma mx_lc_O_hasFDerivAt (z : Pos) :
    HasFDerivAt (fun w : Pos => mx_h (‖w‖ ^ 2 / 50 ^ 2)) (fderiv ℝ (fun w : Pos => mx_h (‖w‖ ^ 2 / 50 ^ 2)) z) z :=
  ((mx_O_contDiff.differentiable (by simp)) z).hasFDerivAt

/-- `x`-derivative of `mx_ga` in direction `y`, for fixed `v` (formula L0). -/
theorem mx_lc_fderiv_x (U hh B' s2 : ℝ) (x y v : Pos) (hB : 0 < B') :
    fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v) x y =
      -(s2 / U) * mx_r (‖v‖ ^ 2 / U ^ 2) *
        (fderiv ℝ (fun w : Pos => mx_h (‖w‖ ^ 2 / 50 ^ 2)) (B'⁻¹ • mx_p x v) (B'⁻¹ • mx_p y v) *
            mx_t1 (mx_sig x v / hh) * mx_t2 (mx_sig x v / B') +
          mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) * (deriv mx_t1 (mx_sig x v / hh) * (mx_sig y v / hh)) *
            mx_t2 (mx_sig x v / B') +
          mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x v / hh) *
            (deriv mx_t2 (mx_sig x v / B') * (mx_sig y v / B'))) := by
  by_cases hR : mx_r (‖v‖ ^ 2 / U ^ 2) = 0
  · have hfun : (fun x' : Pos => mx_ga U hh B' s2 x' v) = fun _ => (0 : ℝ) := by
      funext x'
      simp [mx_ga, hR]
    rw [hfun]
    simp [hR]
  · have hv0 : v ≠ 0 := by
      rintro rfl
      apply hR
      exact mx_r_zero_of_le (by norm_num)
    have hH : HasFDerivAt (fun x' : Pos => mx_h (‖B'⁻¹ • mx_p x' v‖ ^ 2 / 50 ^ 2))
        ((fderiv ℝ (fun w : Pos => mx_h (‖w‖ ^ 2 / 50 ^ 2)) (B'⁻¹ • mx_p x v)).comp
          (B'⁻¹ • (ContinuousLinearMap.id ℝ Pos - (innerSL ℝ (mx_N v)).smulRight (mx_N v)))) x :=
      (mx_lc_O_hasFDerivAt (B'⁻¹ • mx_p x v)).comp x
        (f := fun x' : Pos => B'⁻¹ • mx_p x' v)
        ((mx_lc_p_hasFDerivAt v x).const_smul B'⁻¹ : _)
    have hT1 := (mx_lc_t1_hasDerivAt (mx_sig x v / hh)).comp_hasFDerivAt x
      (mx_lc_sigdiv_hasFDerivAt v x hh)
    have hT2 := (mx_lc_t2_hasDerivAt (mx_sig x v / B')).comp_hasFDerivAt x
      (mx_lc_sigdiv_hasFDerivAt v x B')
    have hfun : (fun x' : Pos => mx_ga U hh B' s2 x' v) = fun y' : Pos =>
        (-(s2 / U) * mx_r (‖v‖ ^ 2 / U ^ 2)) *
          (mx_h (‖B'⁻¹ • mx_p y' v‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig y' v / hh) *
            mx_t2 (mx_sig y' v / B')) := by
      funext y'
      simp only [mx_ga]
      rw [mx_O_eq hB]
      ring
    have hD : HasFDerivAt (fun x' : Pos => mx_ga U hh B' s2 x' v)
        ((-(s2 / U) * mx_r (‖v‖ ^ 2 / U ^ 2)) •
          ((mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x v / hh)) •
              (deriv mx_t2 (mx_sig x v / B') • (B'⁻¹ • innerSL ℝ (mx_N v))) +
            mx_t2 (mx_sig x v / B') •
              (mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) • (deriv mx_t1 (mx_sig x v / hh) • (hh⁻¹ • innerSL ℝ (mx_N v))) +
                mx_t1 (mx_sig x v / hh) •
                  (fderiv ℝ (fun w : Pos => mx_h (‖w‖ ^ 2 / 50 ^ 2)) (B'⁻¹ • mx_p x v)).comp
                    (B'⁻¹ • (ContinuousLinearMap.id ℝ Pos - (innerSL ℝ (mx_N v)).smulRight (mx_N v)))))) x := by
      rw [hfun]
      exact (((hH.mul hT1).mul hT2).const_mul (-(s2 / U) * mx_r (‖v‖ ^ 2 / U ^ 2)))
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, add_apply, sub_apply,
      mx_lc_sig_apply, smul_eq_mul]
    rw [show y - mx_sig y v • mx_N v = mx_p y v from rfl]
    ring

lemma mx_lc_sig_self {v : Pos} (hv : v ≠ 0) : mx_sig v v = ‖v‖ := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp only [mx_sig, mx_N, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

lemma mx_lc_p_self {v : Pos} (hv : v ≠ 0) : mx_p v v = 0 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp only [mx_p, mx_lc_sig_self hv, mx_N, smul_smul, mul_inv_cancel₀ hn, one_smul]
  simp [sub_self]

lemma mx_lc_r_one {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 4) : mx_r s = 1 := by
  unfold mx_r
  rw [mx_h_one (by linarith : s / 4 ≤ 1), mx_h_zero (by linarith : (4 : ℝ) ≤ 16 * s)]
  norm_num

/-- Value of the `x`-derivative at `y = v`: the term with `fderiv O` vanishes. -/
lemma mx_lc_D_self (U hh B' s2 : ℝ) (x v : Pos) (hB : 0 < B') (hv : v ≠ 0) :
    fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v) x v =
      -(s2 / U) * mx_r (‖v‖ ^ 2 / U ^ 2) *
        (mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) * (deriv mx_t1 (mx_sig x v / hh) * (‖v‖ / hh)) *
            mx_t2 (mx_sig x v / B') +
          mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x v / hh) *
            (deriv mx_t2 (mx_sig x v / B') * (‖v‖ / B'))) := by
  rw [mx_lc_fderiv_x U hh B' s2 x v v hB, mx_lc_p_self hv, smul_zero, ContinuousLinearMap.map_zero,
    zero_mul, mx_lc_sig_self hv]
  ring

lemma mx_lc_sq_id {x v : Pos} (hv : v ≠ 0) : ‖mx_p x v‖ ^ 2 + mx_sig x v ^ 2 = ‖x‖ ^ 2 := by
  have hn : ‖mx_N v‖ = 1 := mx_N_norm hv
  have e : ‖mx_p x v‖ ^ 2 = ‖x - mx_sig x v • mx_N v‖ ^ 2 := rfl
  have hs : inner ℝ x (mx_N v) = mx_sig x v := rfl
  rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, Real.norm_eq_abs, mul_one,
    sq_abs, hs]
  ring

lemma mx_lc_p_le {x v : Pos} (hv : v ≠ 0) : ‖mx_p x v‖ ≤ ‖x‖ := by
  have h := mx_lc_sq_id (x := x) hv
  nlinarith [sq_nonneg (mx_sig x v), norm_nonneg (mx_p x v), norm_nonneg x]

lemma mx_lc_sig_le {x v : Pos} (hv : v ≠ 0) : |mx_sig x v| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x (mx_N v)
  rw [mx_N_norm hv, mul_one] at h
  exact h

/-- If the support indicator fails, one of the four factors of the two summands vanishes. -/
lemma mx_lc_vanish (U hh B' : ℝ) (x v : Pos) (hU : 0 < U) (hB : 0 < B') (hhB : 1000 * B' ≤ hh)
    (hS : ¬ (U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B')) :
    mx_r (‖v‖ ^ 2 / U ^ 2) = 0 ∨
      (mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) = 0) ∨
      (deriv mx_t1 (mx_sig x v / hh) = 0 ∧ mx_t1 (mx_sig x v / hh) = 0) ∨
      (deriv mx_t2 (mx_sig x v / B') = 0 ∧ mx_t2 (mx_sig x v / B') = 0) := by
  have hh0 : 0 < hh := by linarith
  have hO : mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) = mx_h (‖mx_p x v‖ ^ 2 / (50 * B') ^ 2) := by
    rw [mx_O_eq hB]
  by_cases h1 : ‖v‖ < U / 4 ∨ 4 * U < ‖v‖
  · left
    rcases h1 with h | h
    · exact mx_r_zero_of_le (by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg v])
    · exact mx_r_zero_of_ge (by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [norm_nonneg v])
  rw [not_or, not_lt, not_lt] at h1
  by_cases h2 : 100 * B' < ‖mx_p x v‖
  · right; left
    rw [hO]
    apply mx_h_zero
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [not_lt] at h2
  by_cases h3 : mx_sig x v < -2 * hh
  · right; right; left
    have hl : mx_sig x v / hh < -2 := by rw [div_lt_iff₀ hh0]; linarith
    exact ⟨mx_t1_deriv_zero (Or.inl hl), mx_t1_zero hl.le⟩
  rw [not_lt] at h3
  by_cases h4 : 60 * B' < mx_sig x v
  · right; right; right
    have hl : 60 ≤ mx_sig x v / B' := by rw [le_div_iff₀ hB]; linarith
    exact ⟨by rw [mx_t2_deriv, mx_bp_zero (Or.inr hl), zero_div, neg_zero], mx_t2_zero hl⟩
  rw [not_lt] at h4
  exact absurd ⟨h1.1, h1.2, h2, h3, h4⟩ hS


set_option maxHeartbeats 400000 in
/-- (b1) lower bound for the `x`-derivative of `mx_ga` in the direction `v`. -/
theorem mx_ga_b1 : ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
    ∀ (U hh B' s2 : ℝ) (x v : Pos), 0 < U → 0 < B' → 1000 * B' ≤ hh → 0 ≤ s2 →
      fderiv ℝ (fun x' : Pos => mx_ga U hh B' s2 x' v) x v ≥
        c₁ * s2 / B' * (if ‖x‖ ≤ 48 * B' ∧ U / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * U then 1 else 0) -
        C * s2 / hh * (if U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B' then 1 else 0) := by
  have hcont : Continuous (deriv mx_t1) := mx_t1_contDiff.continuous_deriv (by simp)
  obtain ⟨K1, hK1⟩ := hcont.bounded_above_of_compact_support mx_t1_deriv_compact
  have hK1' : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0)
  have hZ := mx_Z_pos
  refine ⟨1 / (2 * mx_Z), 4 * K1 + 1, by positivity, by positivity, ?_⟩
  intro U hh B' s2 x v hU hB hhB hs
  have hh0 : 0 < hh := by linarith
  have hsh : 0 ≤ s2 / hh := div_nonneg hs hh0.le
  by_cases hS : U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
      -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B'
  swap
  · -- the support indicator fails: the derivative vanishes, and so does the indicator of `G`
    have hnG : ¬ (‖x‖ ≤ 48 * B' ∧ U / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * U) := by
      rintro ⟨hx, hv1, hv2⟩
      have hvne : v ≠ 0 := by
        intro h; rw [h, norm_zero] at hv1; linarith
      have hσ := mx_lc_sig_le (x := x) hvne
      have hp := mx_lc_p_le (x := x) hvne
      exact hS ⟨by linarith, by linarith, by linarith, by linarith [abs_le.1 hσ], by linarith [abs_le.1 hσ]⟩
    rw [if_neg hS, if_neg hnG]
    simp only [mul_zero, sub_zero]
    by_cases hv0 : v = 0
    · have hA : mx_r (‖v‖ ^ 2 / U ^ 2) = 0 := by
        rw [hv0, norm_zero]
        exact mx_r_zero_of_le (by norm_num)
      rw [mx_lc_fderiv_x U hh B' s2 x v v hB, hA]
      simp
    · rcases mx_lc_vanish U hh B' x v hU hB hhB hS with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [mx_lc_D_self U hh B' s2 x v hB hv0, h]
        simp
      · rw [mx_lc_D_self U hh B' s2 x v hB hv0, h]
        simp
      · rw [mx_lc_D_self U hh B' s2 x v hB hv0, h1, h2]
        simp
      · rw [mx_lc_D_self U hh B' s2 x v hB hv0, h1, h2]
        simp
  rw [if_pos hS]
  obtain ⟨hv1, hv2, hp, hσ1, hσ2⟩ := hS
  have hvne : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv1; linarith
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hvne
  rw [mx_lc_D_self U hh B' s2 x v hB hvne]
  have hA0 : 0 ≤ mx_r (‖v‖ ^ 2 / U ^ 2) := (mx_r_bounds _).1
  have hA1 : mx_r (‖v‖ ^ 2 / U ^ 2) ≤ 1 := (mx_r_bounds _).2
  have hH0 : 0 ≤ mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) := mx_h_nonneg _
  have hH1 : mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) ≤ 1 := mx_h_le_one _
  have hT10 : 0 ≤ mx_t1 (mx_sig x v / hh) := (mx_t1_bounds _).1
  have hT20 : 0 ≤ mx_t2 (mx_sig x v / B') := (mx_t2_bounds _).1
  have hT21 : mx_t2 (mx_sig x v / B') ≤ 1 := (mx_t2_bounds _).2
  have hd1 : |deriv mx_t1 (mx_sig x v / hh)| ≤ K1 := by
    have := hK1 (mx_sig x v / hh)
    rwa [Real.norm_eq_abs] at this
  have hd2 : deriv mx_t2 (mx_sig x v / B') = -(mx_bp (mx_sig x v / B') / mx_Z) := mx_t2_deriv _
  have hd2n : deriv mx_t2 (mx_sig x v / B') ≤ 0 := by
    rw [hd2]
    have := div_nonneg (mx_bp_nonneg (mx_sig x v / B')) hZ.le
    linarith
  -- the two summands
  set A := mx_r (‖v‖ ^ 2 / U ^ 2) with hAdef
  set H := mx_h (‖B'⁻¹ • mx_p x v‖ ^ 2 / 50 ^ 2) with hHdef
  set T1 := mx_t1 (mx_sig x v / hh) with hT1def
  set T2 := mx_t2 (mx_sig x v / B') with hT2def
  set d1 := deriv mx_t1 (mx_sig x v / hh) with hd1def
  set d2 := deriv mx_t2 (mx_sig x v / B') with hd2def
  set M1 := (s2 / U) * (‖v‖ / hh) with hM1def
  set M2 := (s2 / U) * (‖v‖ / B') with hM2def
  set P1 := A * H * T2 * d1 with hP1def
  set P2 := A * H * T1 * (-d2) with hP2def
  have hD : -(s2 / U) * A * (H * (d1 * (‖v‖ / hh)) * T2 + H * T1 * (d2 * (‖v‖ / B')))
      = -M1 * P1 + M2 * P2 := by
    rw [hM1def, hM2def, hP1def, hP2def]
    ring
  rw [hD]
  have hM1nn : 0 ≤ M1 := by rw [hM1def]; exact mul_nonneg (div_nonneg hs hU.le) (div_nonneg (norm_nonneg v) hh0.le)
  have hM2nn : 0 ≤ M2 := by rw [hM2def]; exact mul_nonneg (div_nonneg hs hU.le) (div_nonneg (norm_nonneg v) hB.le)
  have hP2nn : 0 ≤ P2 := by
    rw [hP2def]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA0 hH0) hT10) (by linarith)
  have hP1le : P1 ≤ K1 := by
    have h2 : A * H * T2 ≤ 1 := mul_le_one₀ (mul_le_one₀ hA1 hH0 hH1) hT20 hT21
    have h3 : 0 ≤ A * H * T2 := mul_nonneg (mul_nonneg hA0 hH0) hT20
    have habs : |P1| ≤ K1 := by
      rw [hP1def, abs_mul, abs_of_nonneg h3]
      calc A * H * T2 * |d1| ≤ 1 * K1 := mul_le_mul h2 hd1 (abs_nonneg _) zero_le_one
        _ = K1 := one_mul _
    exact (abs_le.1 habs).2
  have hM1le : M1 ≤ 4 * (s2 / hh) := by
    have e : M1 = (s2 / hh) * (‖v‖ / U) := by rw [hM1def]; ring
    have hvU : ‖v‖ / U ≤ 4 := by rw [div_le_iff₀ hU]; linarith
    have hvU' := mul_le_mul_of_nonneg_left hvU hsh
    rw [e]
    linarith
  -- lower bound of the first summand
  have hlow1 : -(4 * K1 * (s2 / hh)) ≤ -M1 * P1 := by
    have : M1 * P1 ≤ M1 * K1 := mul_le_mul_of_nonneg_left hP1le hM1nn
    have : M1 * K1 ≤ 4 * (s2 / hh) * K1 := mul_le_mul_of_nonneg_right hM1le hK1'
    linarith
  by_cases hG : ‖x‖ ≤ 48 * B' ∧ U / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * U
  · rw [if_pos hG]
    obtain ⟨hx, hvL, hvR⟩ := hG
    have hσabs : |mx_sig x v| ≤ 48 * B' := le_trans (mx_lc_sig_le hvne) hx
    have hpx : ‖mx_p x v‖ ≤ 48 * B' := le_trans (mx_lc_p_le hvne) hx
    have hAeq : A = 1 := by
      rw [hAdef]
      apply mx_lc_r_one
      · rw [le_div_iff₀ (by positivity)]
        have h := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ U / 2) hvL
        have e1 : ‖v‖ ^ 2 = ‖v‖ * ‖v‖ := sq _
        have e2 : U ^ 2 = U * U := sq _
        linarith
      · rw [div_le_iff₀ (by positivity)]
        have h := mul_self_le_mul_self (norm_nonneg v) hvR
        have e1 : ‖v‖ ^ 2 = ‖v‖ * ‖v‖ := sq _
        have e2 : (2 * U) ^ 2 = 4 * (U * U) := by ring
        linarith
    have hHeq : H = 1 := by
      rw [hHdef, mx_O_eq hB]
      apply mx_h_one
      rw [div_le_one (by positivity)]
      have h := mul_self_le_mul_self (norm_nonneg (mx_p x v)) (hpx.trans (by linarith : 48 * B' ≤ 50 * B'))
      have e1 : ‖mx_p x v‖ ^ 2 = ‖mx_p x v‖ * ‖mx_p x v‖ := sq _
      have e2 : (50 * B') ^ 2 = (50 * B') * (50 * B') := sq _
      linarith
    have hT1eq : T1 = 1 := by
      rw [hT1def]
      apply mx_t1_one
      rw [le_div_iff₀ hh0]
      linarith [abs_le.1 hσabs]
    have hbp : |mx_sig x v / B'| ≤ 50 := by
      rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
      linarith [abs_le.1 hσabs]
    have hd2eq : d2 = -(1 / mx_Z) := by
      rw [hd2def, mx_t2_deriv, mx_bp_one hbp]
    have hP2eq : P2 = 1 / mx_Z := by
      rw [hP2def, hAeq, hHeq, hT1eq, hd2eq]
      ring
    have hM2lo : s2 / (2 * B') ≤ M2 := by
      rw [hM2def]
      have e : s2 / (2 * B') = (s2 / U) * (U / 2 / B') := by field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hs hU.le)
      exact div_le_div_of_nonneg_right hvL hB.le
    have hfin : s2 / (2 * B') * (1 / mx_Z) ≤ M2 * P2 := by
      rw [hP2eq]
      exact mul_le_mul_of_nonneg_right hM2lo (by positivity)
    have hfinal : 1 / (2 * mx_Z) * s2 / B' = s2 / (2 * B') * (1 / mx_Z) := by
      field_simp
    have e : (4 * K1 + 1) * s2 / hh * 1 = 4 * K1 * (s2 / hh) + s2 / hh := by ring
    rw [hfinal, e]
    linarith
  · rw [if_neg hG]
    have : 0 ≤ M2 * P2 := mul_nonneg hM2nn hP2nn
    have e : (4 * K1 + 1) * s2 / hh * 1 = 4 * K1 * (s2 / hh) + s2 / hh := by ring
    rw [e]
    linarith

/-- Outside the indicator, the strict failing conditions hold near `v` (fixed `x`). -/
lemma mx_le_nS_ev {U hh B' : ℝ} (hU : 0 < U) (x v : Pos)
    (hns : ¬ (U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
          -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B')) :
    ∀ᶠ w in 𝓝 v, (‖w‖ < U / 4 ∨ 4 * U < ‖w‖ ∨ 100 * B' < ‖mx_p x w‖ ∨
      mx_sig x w < -2 * hh ∨ 60 * B' < mx_sig x w) := by
  by_cases h1 : ‖v‖ < U / 4
  · exact ((continuous_norm.continuousAt (x := v)).eventually_lt continuousAt_const h1).mono
      fun w hw => Or.inl hw
  by_cases h2 : 4 * U < ‖v‖
  · exact (continuousAt_const.eventually_lt (continuous_norm.continuousAt (x := v)) h2).mono
      fun w hw => Or.inr (Or.inl hw)
  have hv1 : U / 4 ≤ ‖v‖ := not_lt.1 h1
  have hvne : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv1
    linarith
  have hp : ContinuousAt (fun w => ‖mx_p x w‖) v := (mx_p_contDiffAt x hvne).continuousAt.norm
  have hσ : ContinuousAt (fun w => mx_sig x w) v := (mx_sig_contDiffAt x hvne).continuousAt
  by_cases h3 : 100 * B' < ‖mx_p x v‖
  · exact (continuousAt_const.eventually_lt hp h3).mono fun w hw => Or.inr (Or.inr (Or.inl hw))
  by_cases h4 : mx_sig x v < -2 * hh
  · exact (hσ.eventually_lt continuousAt_const h4).mono
      fun w hw => Or.inr (Or.inr (Or.inr (Or.inl hw)))
  by_cases h5 : 60 * B' < mx_sig x v
  · exact (continuousAt_const.eventually_lt hσ h5).mono
      fun w hw => Or.inr (Or.inr (Or.inr (Or.inr hw)))
  exact absurd ⟨hv1, not_lt.1 h2, not_lt.1 h3, not_lt.1 h4, not_lt.1 h5⟩ hns

lemma mx_le_lnA (O : Pos → ℝ) (hOs : ContDiff ℝ (⊤ : ℕ∞) O) (KA : ℝ)
    (hr : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_r y‖ ≤ KA)
    (ha : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_t1 y‖ ≤ KA)
    (hb : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_t2 y‖ ≤ KA)
    (hO : ∀ i : ℕ, i ≤ 3 → ∀ z : Pos, ‖iteratedFDeriv ℝ i O z‖ ≤ KA) :
    ∃ C : ℝ, ∀ (U B' hh R : ℝ), 0 < U → 0 < B' → B' ≤ hh → B' ≤ R →
      ∀ (x v : Pos), ‖x‖ ≤ R → U / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 * U → ∀ m : ℕ, m ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_r (‖v'‖ ^ 2 / U ^ 2) * O (B'⁻¹ • mx_p x v') *
          mx_t1 (mx_sig x v' / hh) * mx_t2 (mx_sig x v' / B')) v‖ ≤ C * (R / (B' * U)) ^ m :=
  mx_ln_base KA mx_r mx_t1 mx_t2 O mx_r_contDiff mx_t1_contDiff mx_t2_contDiff hOs hr ha hb hO

lemma mx_le_lnB (KA : ℝ) (hr : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_r y‖ ≤ KA)
    (ha : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i (deriv mx_t1) y‖ ≤ KA)
    (hb : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_t2 y‖ ≤ KA)
    (hO : ∀ i : ℕ, i ≤ 3 → ∀ z : Pos, ‖iteratedFDeriv ℝ i (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) z‖ ≤ KA) :
    ∃ C : ℝ, ∀ (U B' hh R : ℝ), 0 < U → 0 < B' → B' ≤ hh → B' ≤ R →
      ∀ (x v : Pos), ‖x‖ ≤ R → U / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 * U → ∀ m : ℕ, m ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_r (‖v'‖ ^ 2 / U ^ 2) *
          mx_h (‖B'⁻¹ • mx_p x v'‖ ^ 2 / 50 ^ 2) * deriv mx_t1 (mx_sig x v' / hh) *
          mx_t2 (mx_sig x v' / B')) v‖ ≤ C * (R / (B' * U)) ^ m :=
  mx_ln_base KA mx_r (deriv mx_t1) mx_t2 (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) mx_r_contDiff
    (contDiff_infty_iff_deriv.1 mx_t1_contDiff).2 mx_t2_contDiff mx_O_contDiff hr ha hb hO

lemma mx_le_lnC (KA : ℝ) (hr : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_r y‖ ≤ KA)
    (ha : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i mx_t1 y‖ ≤ KA)
    (hb : ∀ i : ℕ, i ≤ 3 → ∀ y : ℝ, ‖iteratedFDeriv ℝ i (deriv mx_t2) y‖ ≤ KA)
    (hO : ∀ i : ℕ, i ≤ 3 → ∀ z : Pos, ‖iteratedFDeriv ℝ i (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) z‖ ≤ KA) :
    ∃ C : ℝ, ∀ (U B' hh R : ℝ), 0 < U → 0 < B' → B' ≤ hh → B' ≤ R →
      ∀ (x v : Pos), ‖x‖ ≤ R → U / 4 ≤ ‖v‖ → ‖v‖ ≤ 4 * U → ∀ m : ℕ, m ≤ 3 →
      ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_r (‖v'‖ ^ 2 / U ^ 2) *
          mx_h (‖B'⁻¹ • mx_p x v'‖ ^ 2 / 50 ^ 2) * mx_t1 (mx_sig x v' / hh) *
          deriv mx_t2 (mx_sig x v' / B')) v‖ ≤ C * (R / (B' * U)) ^ m :=
  mx_ln_base KA mx_r mx_t1 (deriv mx_t2) (fun y : Pos => mx_h (‖y‖ ^ 2 / 50 ^ 2)) mx_r_contDiff
    mx_t1_contDiff (contDiff_infty_iff_deriv.1 mx_t2_contDiff).2 mx_O_contDiff hr ha hb hO

end ChaosF.Proofs
