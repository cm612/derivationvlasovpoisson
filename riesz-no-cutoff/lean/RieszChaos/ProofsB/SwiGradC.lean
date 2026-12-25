module

public import RieszChaos.ProofsB.SwiGrad

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The derivative of `smoothExtend χ` on `(-∞, 1]` vanishes. -/
theorem swi_se_deriv_of_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : r ≤ 1) :
    deriv (smoothExtend χ) r = 0 := by
  have hd : DifferentiableAt ℝ (smoothExtend χ) r :=
    ((contDiff_smoothExtend hχ).differentiable (by simp)).differentiableAt
  have h1 : HasDerivWithinAt (smoothExtend χ) (deriv (smoothExtend χ) r) (Iic r) r :=
    hd.hasDerivAt.hasDerivWithinAt
  have hc : ∀ x, x ≤ 1 → smoothExtend χ x = 1 := by
    intro x hx
    unfold smoothExtend
    split_ifs with h
    · exact hχ.eq_one 0 le_rfl (by norm_num)
    · exact hχ.eq_one x (not_le.mp h).le hx
  have h2 : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Iic r) r :=
    hasDerivWithinAt_const r _ _
  have h3 : HasDerivWithinAt (smoothExtend χ) 0 (Iic r) r :=
    h2.congr (fun x hx => hc x (le_trans hx hr)) (hc r hr)
  exact (uniqueDiffWithinAt_Iic r).eq_deriv _ h1 h3

/-- The derivative of `smoothExtend χ` on `[2, ∞)` vanishes. -/
theorem swi_se_deriv_of_two_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 2 ≤ r) :
    deriv (smoothExtend χ) r = 0 := by
  have hd : DifferentiableAt ℝ (smoothExtend χ) r :=
    ((contDiff_smoothExtend hχ).differentiable (by simp)).differentiableAt
  have h1 : HasDerivWithinAt (smoothExtend χ) (deriv (smoothExtend χ) r) (Ici r) r :=
    hd.hasDerivAt.hasDerivWithinAt
  have hc : ∀ x, 2 ≤ x → smoothExtend χ x = 0 := by
    intro x hx
    unfold smoothExtend
    split_ifs with h
    · linarith
    · exact hχ.eq_zero x hx
  have h2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici r) r :=
    hasDerivWithinAt_const r _ _
  have h3 : HasDerivWithinAt (smoothExtend χ) 0 (Ici r) r :=
    h2.congr (fun x hx => hc x (le_trans hr hx)) (hc r hr)
  exact (uniqueDiffWithinAt_Ici r).eq_deriv _ h1 h3

/-- A global bound for the derivative of the smooth cutoff. -/
theorem swi_se_deriv_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ r : ℝ, |deriv (smoothExtend χ) r| ≤ M0 := by
  have hcont : ContinuousOn (deriv (smoothExtend χ)) (Icc 1 2) :=
    ((contDiff_smoothExtend hχ).continuous_deriv (by simp)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun r => ?_⟩
  by_cases h1 : r ≤ 1
  · rw [swi_se_deriv_of_le_one hχ h1]; simp
  by_cases h2 : 2 ≤ r
  · rw [swi_se_deriv_of_two_le hχ h2]; simp
  · have hr : r ∈ Icc (1:ℝ) 2 := ⟨by linarith [not_le.mp h1], by linarith [not_le.mp h2]⟩
    exact le_trans (by simpa using hC r hr) (le_max_left _ _)

/-- On the support, `‖Y + τ* W‖² ≤ 8 B²`. -/
theorem swi_e_sq_le_of_le (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Y W : Pos)
    (hS : switchMinimum row N Y W ≤ 8) :
    ‖Y + switchMinimizer row N Y W • W‖ ^ 2 ≤ 8 * predictionRadius row N (signB row N) W ^ 2 := by
  have hB := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hq : switchMinimum row N Y W = ‖Y + switchMinimizer row N Y W • W‖ ^ 2 /
      predictionRadius row N (signB row N) W ^ 2 + switchMinimizer row N Y W ^ 2 / signm row N ^ 2 :=
    rfl
  have h0 : 0 ≤ switchMinimizer row N Y W ^ 2 / signm row N ^ 2 := by positivity
  have h1 : ‖Y + switchMinimizer row N Y W • W‖ ^ 2 / predictionRadius row N (signB row N) W ^ 2 ≤ 8 := by
    linarith
  rwa [div_le_iff₀ (by positivity)] at h1

/-- Derivative of the cutoff composed with the switch minimum along a velocity line.
The constant `M0` depends only on `χ`. -/
theorem swi_cutoff_line_deriv {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ}
    (hN : 1 ≤ N) (hθ1 : predictionTheta row N (signB row N) ≤ 1) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ Y W u : Pos, ∃ D : ℝ,
      HasDerivAt (fun t : ℝ => smoothExtend χ ((1 / 4 : ℝ) * switchMinimum row N Y (W + t • u))) D 0 ∧
      |D| ≤ (M0 / 4) * (if switchMinimum row N Y W ≤ 8 then 1 else 0) *
        (6 * |switchMinimizer row N Y W| / predictionRadius row N (signB row N) W +
          18 * |predictionP row| / predictionRho row N (signB row N) W) * ‖u‖ := by
  obtain ⟨M0, hM0, hbd⟩ := swi_se_deriv_bound hχ
  refine ⟨M0, hM0, fun Y W u => ?_⟩
  obtain ⟨DF, hDF, hDFb⟩ := swi_minimum_line_deriv_W row hN hθ1 Y W u
  have hB := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hρ := predictionRho_pos row N (signB row N) W (predictionTheta_pos row hN (swi_signB_pos row hN))
  have harg : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * switchMinimum row N Y (W + t • u))
      ((1 / 4 : ℝ) * DF) 0 := hDF.const_mul (1 / 4 : ℝ)
  have hse : HasDerivAt (smoothExtend χ)
      (deriv (smoothExtend χ) ((1 / 4 : ℝ) * switchMinimum row N Y (W + (0 : ℝ) • u)))
      ((1 / 4 : ℝ) * switchMinimum row N Y (W + (0 : ℝ) • u)) :=
    ((contDiff_smoothExtend hχ).differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp := hse.comp 0 harg
  refine ⟨_, hcomp, ?_⟩
  simp only [zero_smul, add_zero] at hcomp ⊢
  by_cases hS : switchMinimum row N Y W ≤ 8
  · rw [if_pos hS]
    have he := swi_e_sq_le_of_le row hN Y W hS
    have hBe : ‖Y + switchMinimizer row N Y W • W‖ ≤ 3 * predictionRadius row N (signB row N) W := by
      nlinarith [norm_nonneg (Y + switchMinimizer row N Y W • W)]
    have hD2 : |DF| ≤ 6 * |switchMinimizer row N Y W| / predictionRadius row N (signB row N) W * ‖u‖ +
        18 * |predictionP row| / predictionRho row N (signB row N) W * ‖u‖ := by
      refine le_trans hDFb ?_
      have hpos : 0 ≤ |predictionP row| := abs_nonneg _
      have e1 : 2 * |switchMinimizer row N Y W| * ‖Y + switchMinimizer row N Y W • W‖ * ‖u‖ /
          predictionRadius row N (signB row N) W ^ 2 ≤
          6 * |switchMinimizer row N Y W| / predictionRadius row N (signB row N) W * ‖u‖ := by
        rw [div_le_iff₀ (by positivity)]
        have : 2 * |switchMinimizer row N Y W| * ‖Y + switchMinimizer row N Y W • W‖ * ‖u‖ ≤
            2 * |switchMinimizer row N Y W| * (3 * predictionRadius row N (signB row N) W) * ‖u‖ := by
          gcongr
        have h6 : 6 * |switchMinimizer row N Y W| / predictionRadius row N (signB row N) W * ‖u‖ *
            predictionRadius row N (signB row N) W ^ 2 =
            6 * |switchMinimizer row N Y W| * ‖u‖ * predictionRadius row N (signB row N) W := by
          field_simp
        rw [h6]; nlinarith
      have e2 : 2 * |predictionP row| * ‖Y + switchMinimizer row N Y W • W‖ ^ 2 * ‖u‖ /
          (predictionRho row N (signB row N) W * predictionRadius row N (signB row N) W ^ 2) ≤
          18 * |predictionP row| / predictionRho row N (signB row N) W * ‖u‖ := by
        rw [div_le_iff₀ (by positivity)]
        have hb2 : ‖Y + switchMinimizer row N Y W • W‖ ^ 2 ≤ 9 * predictionRadius row N (signB row N) W ^ 2 := by
          nlinarith
        have : 2 * |predictionP row| * ‖Y + switchMinimizer row N Y W • W‖ ^ 2 * ‖u‖ ≤
            2 * |predictionP row| * (9 * predictionRadius row N (signB row N) W ^ 2) * ‖u‖ := by
          gcongr
        have h18 : 18 * |predictionP row| / predictionRho row N (signB row N) W * ‖u‖ *
            (predictionRho row N (signB row N) W * predictionRadius row N (signB row N) W ^ 2) =
            18 * |predictionP row| * ‖u‖ * predictionRadius row N (signB row N) W ^ 2 := by
          field_simp
        rw [h18]; nlinarith
      linarith
    have hdv' := hbd ((1 / 4 : ℝ) * switchMinimum row N Y W)
    have hX0 : 0 ≤ |DF| := abs_nonneg _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    calc |deriv (smoothExtend χ) ((1 / 4 : ℝ) * switchMinimum row N Y W)| * (1 / 4 * |DF|)
        ≤ M0 * (1 / 4 * (6 * |switchMinimizer row N Y W| / predictionRadius row N (signB row N) W * ‖u‖ +
          18 * |predictionP row| / predictionRho row N (signB row N) W * ‖u‖)) :=
          mul_le_mul hdv' (by linarith) (by positivity) hM0
      _ = (M0 / 4) * 1 * (6 * |switchMinimizer row N Y W| / predictionRadius row N (signB row N) W +
          18 * |predictionP row| / predictionRho row N (signB row N) W) * ‖u‖ := by ring
  · rw [if_neg hS]
    have hF : (2 : ℝ) ≤ (1 / 4 : ℝ) * switchMinimum row N Y W := by
      have := not_le.mp hS
      linarith
    rw [swi_se_deriv_of_two_le hχ hF, zero_mul, abs_zero]
    simp

/-- `θ_b ≤ 1` on the two rows, for `N ≥ 1`. -/
theorem swi_theta_le_one (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    predictionTheta row N (signB row N) ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [swi_theta_eq_rpow row hN]
  apply Real.rpow_le_one_of_one_le_of_nonpos hN1
  rcases hrow with rfl | rfl <;> norm_num [predictionP, scalesRowSubcritical, scalesRowCoulomb]

/-- `p = 1/(1-d) ≥ 0` on the two rows. -/
theorem swi_predictionP_nonneg (row : ScalesRow) (hrow : IsSignScaleRow row) :
    0 ≤ predictionP row := by
  rcases hrow with rfl | rfl <;> norm_num [predictionP, scalesRowSubcritical, scalesRowCoulomb]

/-- `ρ_l(W) ≤ 1` when `θ_l ≤ 1`. -/
theorem swi_rho_le_one (row : ScalesRow) (N : ℕ) (lval : ℝ) (hθ1 : predictionTheta row N lval ≤ 1)
    (hθ0 : 0 ≤ predictionTheta row N lval) (W : Pos) : predictionRho row N lval W ≤ 1 := by
  unfold predictionRho
  rw [Real.sqrt_le_one, div_le_one (by positivity)]
  nlinarith [norm_nonneg W]

/-- `B_l(W) ≥ l` on the two rows, for `N ≥ 1` and `θ_l ≤ 1`. -/
theorem swi_radius_ge (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hθ1 : predictionTheta row N lval ≤ 1) (hp : 0 ≤ predictionP row) (W : Pos) :
    lval ≤ predictionRadius row N lval W := by
  unfold predictionRadius
  have hθ := predictionTheta_pos row hN hl
  have hρ0 := predictionRho_pos row N lval W hθ
  have hρ1 := swi_rho_le_one row N lval hθ1 hθ.le W
  have : 1 ≤ predictionRho row N lval W ^ (-predictionP row) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 hρ1 (by linarith)
  nlinarith

/-- The velocity derivative of the switch cutoff, weighted by `b/m`: a constant times the
support indicator `S_ik` and `‖u‖` (TeX 1508–1514, `(b/m)|∂_v C| ≲ S`). -/
theorem swi_C_velocity_deriv {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (zi zk : Phase) (u : Pos), ∃ D : ℝ,
      HasDerivAt (fun t : ℝ => switchC χ row N (zi.1, zi.2 + t • u) zk) D 0 ∧
      (signB row N / signm row N) * |D| ≤ K * switchS row N zi zk * ‖u‖ := by
  have hθ1 := swi_theta_le_one row hrow hN
  have hp := swi_predictionP_nonneg row hrow
  have hl : 0 < signB row N := swi_signB_pos row hN
  have hm : 0 < signm row N := swi_m_pos row hN
  obtain ⟨M0, hM0, hcut⟩ := swi_cutoff_line_deriv hχ row hN hθ1
  obtain ⟨c, hc, hsc⟩ := swi_scale_b_le_m_theta row hrow
  refine ⟨(M0 / 4) * (18 + 18 * |predictionP row|), by positivity, fun zi zk u => ?_⟩
  obtain ⟨D, hD, hDb⟩ := hcut (zi.1 - zk.1) (zi.2 - zk.2) u
  refine ⟨D, ?_, ?_⟩
  · have hfun : (fun t : ℝ => switchC χ row N (zi.1, zi.2 + t • u) zk) =
        fun t : ℝ => smoothExtend χ ((1 / 4 : ℝ) * switchMinimum row N (zi.1 - zk.1)
          ((zi.2 - zk.2) + t • u)) := by
      funext t
      have hnn := swi_minimum_nonneg row N (zi.1 - zk.1) (zi.2 + t • u - zk.2)
      unfold switchC
      simp only [position, velocity]
      have hv : zi.2 + t • u - zk.2 = (zi.2 - zk.2) + t • u := by abel
      rw [hv, smoothExtend_eq_chi_of_nonneg hχ (by rw [hv] at hnn; linarith)]
    rw [hfun]
    exact hD
  · have hS' : switchS row N zi zk = if switchMinimum row N (zi.1 - zk.1) (zi.2 - zk.2) ≤ 8
        then 1 else 0 := rfl
    rw [hS']
    by_cases hS : switchMinimum row N (zi.1 - zk.1) (zi.2 - zk.2) ≤ 8
    · rw [if_pos hS] at hDb ⊢
      have hτ := swi_minimizer_le_on_support row hN (zi.1 - zk.1) (zi.2 - zk.2) hS
      have hB := swi_radius_ge row hN hl hθ1 hp (zi.2 - zk.2)
      have hρ1 := swi_rho_le_one row N (signB row N) hθ1 (predictionTheta_pos row hN hl).le (zi.2 - zk.2)
      have hθρ : predictionTheta row N (signB row N) ≤ predictionRho row N (signB row N) (zi.2 - zk.2) := by
        unfold predictionRho
        apply Real.le_sqrt_of_sq_le
        rw [le_div_iff₀ (by positivity)]
        have hθsq : predictionTheta row N (signB row N) ^ 2 ≤ 1 := by
          nlinarith [predictionTheta_pos row hN hl]
        nlinarith [mul_nonneg (sq_nonneg ‖zi.2 - zk.2‖) (sub_nonneg.mpr hθsq)]
      have hρpos := predictionRho_pos row N (signB row N) (zi.2 - zk.2) (predictionTheta_pos row hN hl)
      have hθpos := predictionTheta_pos row hN hl
      have hbm : signB row N / signm row N ≤ predictionTheta row N (signB row N) := by
        have h := hsc N hN
        have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hNc : (N : ℝ) ^ (-c) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
        rw [div_le_iff₀ hm]
        have hθm : 0 ≤ signm row N * predictionTheta row N (signB row N) := by positivity
        nlinarith [h, hNc, hθm]
      set a := signB row N / signm row N with ha
      have ha0 : 0 ≤ a := by positivity
      set τ := switchMinimizer row N (zi.1 - zk.1) (zi.2 - zk.2)
      set B := predictionRadius row N (signB row N) (zi.2 - zk.2)
      set ρ := predictionRho row N (signB row N) (zi.2 - zk.2)
      have hB0 : 0 < B := lt_of_lt_of_le hl hB
      have k1 : a * (6 * |τ| / B) ≤ 18 := by
        have h1 : a * |τ| ≤ 3 * signB row N := by
          rw [ha, div_mul_eq_mul_div, div_le_iff₀ hm]
          have : |τ| * signm row N ≤ 3 * signm row N * signm row N := by
            exact mul_le_mul_of_nonneg_right hτ hm.le
          nlinarith
        rw [show a * (6 * |τ| / B) = 6 * (a * |τ|) / B by ring, div_le_iff₀ hB0]
        nlinarith
      have k2 : a * (18 * |predictionP row| / ρ) ≤ 18 * |predictionP row| := by
        have : a / ρ ≤ 1 := by
          rw [div_le_one hρpos]; linarith
        rw [show a * (18 * |predictionP row| / ρ) = 18 * |predictionP row| * (a / ρ) by ring]
        nlinarith [abs_nonneg (predictionP row)]
      have hDb' : |D| ≤ (M0 / 4) * 1 * (6 * |τ| / B + 18 * |predictionP row| / ρ) * ‖u‖ := by
        simpa using hDb
      have hM4 : 0 ≤ M0 / 4 := by positivity
      have hu : 0 ≤ ‖u‖ := norm_nonneg u
      calc a * |D| ≤ a * ((M0 / 4) * 1 * (6 * |τ| / B + 18 * |predictionP row| / ρ) * ‖u‖) :=
            mul_le_mul_of_nonneg_left hDb' ha0
        _ = (M0 / 4) * ‖u‖ * (a * (6 * |τ| / B) + a * (18 * |predictionP row| / ρ)) := by ring
        _ ≤ (M0 / 4) * ‖u‖ * (18 + 18 * |predictionP row|) := by
            apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM4 hu)
        _ = (M0 / 4) * (18 + 18 * |predictionP row|) * 1 * ‖u‖ := by ring
    · rw [if_neg hS] at hDb ⊢
      have hD0 : |D| ≤ 0 := by simpa using hDb
      have ha0 : 0 ≤ signB row N / signm row N := by positivity
      calc (signB row N / signm row N) * |D| ≤ (signB row N / signm row N) * 0 :=
            mul_le_mul_of_nonneg_left hD0 ha0
        _ = _ := by ring

end RieszChaos.ProofsB
