module

public import RieszChaos.ProofsB.SwiGradC

@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

private theorem cut_minimum_line_bound (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (hθ : predictionTheta row N (signB row N) ≤ 1) (Y W u : Pos)
    (hs : switchMinimum row N Y W ≤ 8) :
    let B := predictionRadius row N (signB row N) W
    let ρ := predictionRho row N (signB row N) W
    ∃ D : ℝ, HasDerivAt (fun t : ℝ => switchMinimum row N Y (W + t • u)) D 0 ∧
      |D| ≤ (6 * (|switchMinimizer row N Y W| / B) + 18 * |predictionP row| * ρ⁻¹) * ‖u‖ := by
  intro B ρ
  obtain ⟨D, hD, hDb⟩ := swi_minimum_line_deriv_W row hN hθ Y W u
  refine ⟨D, hD, hDb.trans ?_⟩
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hρ : 0 < ρ := predictionRho_pos row N (signB row N) W
    (predictionTheta_pos row hN (swi_signB_pos row hN))
  let e := ‖Y + switchMinimizer row N Y W • W‖
  have he : e ^ 2 ≤ 8 * B ^ 2 := swi_e_sq_le_of_le row hN Y W hs
  have he' : e ≤ 3 * B := by nlinarith [show 0 ≤ e from norm_nonneg _]
  change 2 * |switchMinimizer row N Y W| * e * ‖u‖ / B ^ 2 +
    2 * |predictionP row| * e ^ 2 * ‖u‖ / (ρ * B ^ 2) ≤ _
  calc
    _ ≤ 2 * |switchMinimizer row N Y W| * (3 * B) * ‖u‖ / B ^ 2 +
        2 * |predictionP row| * (3 * B) ^ 2 * ‖u‖ / (ρ * B ^ 2) := by gcongr
    _ = _ := by field_simp; ring

private theorem cut_affine_velocity_line {f : Pos → ℝ} {v : Pos}
    (hf : DifferentiableAt ℝ f v) (u : Pos) :
    HasDerivAt (fun t : ℝ => f (v + t • u)) (fderiv ℝ f v u) 0 := by
  have hl : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

set_option backward.isDefEq.respectTransparency true in
private theorem cut_switch_first_velocity_line {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (i j : Phase) (u : Pos) :
    let f := fun v : Pos => switchC χ row N (i.1,v) j
    HasDerivAt (fun t : ℝ => f (i.2 + t • u)) (fderiv ℝ f i.2 u) 0 := by
  intro f
  let e (v : Pos) : Phase × Phase := ((i.1,v),j)
  have h1 : Differentiable ℝ (fun v : Pos => (i.1,v)) :=
    (differentiable_const i.1).prodMk differentiable_id
  have he : Differentiable ℝ e := h1.prodMk (differentiable_const j)
  have hc := swi_C_contDiff hχ row hN
  have hf := hc.differentiable (by simp)
  have hfd := hf.comp he
  change Differentiable ℝ f at hfd
  exact cut_affine_velocity_line (hfd i.2) u

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency true in
/-- Keep the minimizer in the velocity bound instead of replacing it by the
full switch time. This retains the gain at small separations. -/
theorem cut_switch_velocity_sharp {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ i j : Phase,
      let Y := i.1 - j.1
      let W := i.2 - j.2
      let B := predictionRadius row N (signB row N) W
      let ρ := predictionRho row N (signB row N) W
      ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) j) i.2‖ ≤
        C * switchS row N i j * (|switchMinimizer row N Y W| / B + ρ⁻¹) := by
  obtain ⟨M, hM, hMbound⟩ := swi_se_deriv_bound hχ
  -- The bound in the line derivative depends on the univariate cutoff only.
  refine ⟨(M / 4) * (6 + 18 * |predictionP row|), by positivity, ?_⟩
  intro N hN i j Y W B ρ
  have hθ := swi_theta_le_one row hrow hN
  let f := fun v : Pos => switchC χ row N (i.1,v) j
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  have hρ : 0 < ρ := predictionRho_pos row N (signB row N) W
    (predictionTheta_pos row hN (swi_signB_pos row hN))
  have hS : 0 ≤ switchS row N i j := by unfold switchS; split <;> norm_num
  have hq : 0 ≤ |switchMinimizer row N Y W| / B + ρ⁻¹ := by positivity
  have hcoef : 0 ≤ (M / 4) * (6 + 18 * |predictionP row|) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hcoef hS) hq) fun u => ?_
  have hfu := cut_switch_first_velocity_line hχ row hN i j u
  obtain ⟨D, hD, _⟩ := swi_minimum_line_deriv_W row hN hθ Y W u
  have hF : (fun t : ℝ => f (i.2 + t • u)) = fun t : ℝ =>
      smoothExtend χ ((1 / 4 : ℝ) * switchMinimum row N Y (W + t • u)) := by
    funext t
    have hw : i.2 + t • u - j.2 = W + t • u := by dsimp [W]; abel
    have hn := swi_minimum_nonneg row N Y (W + t • u)
    simp only [f, switchC, position, velocity, hw, Y]
    rw [smoothExtend_eq_chi_of_nonneg hχ (by dsimp [Y] at hn; linarith)]
  have harg := hD.const_mul (1 / 4 : ℝ)
  have hcomp := ((contDiff_smoothExtend hχ).differentiable (by simp)
    ((1 / 4 : ℝ) * switchMinimum row N Y (W + (0 : ℝ) • u))).hasDerivAt.comp 0 harg
  change HasDerivAt (fun t : ℝ => f (i.2 + t • u)) (fderiv ℝ f i.2 u) 0 at hfu
  rw [hF] at hfu
  have heq := hfu.unique hcomp
  simp only [zero_smul, add_zero] at heq
  change ‖fderiv ℝ f i.2 u‖ ≤ _
  rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  by_cases hs : switchMinimum row N Y W ≤ 8
  · have hS1 : switchS row N i j = 1 := ite_eq_left hs
    rw [hS1, mul_one]
    obtain ⟨Ds, hDs, hsbound⟩ := cut_minimum_line_bound row hN hθ Y W u hs
    have hDb' : |D| ≤
        (6 * (|switchMinimizer row N Y W| / B) + 18 * |predictionP row| * ρ⁻¹) * ‖u‖ := by
      rw [hD.unique hDs]
      exact hsbound
    calc
      _ ≤ M * (1 / 4 * ((6 * (|switchMinimizer row N Y W| / B) +
          18 * |predictionP row| * ρ⁻¹) * ‖u‖)) := by gcongr; exact hMbound _
      _ ≤ _ := by
        have hcross : 0 ≤ 6 * ρ⁻¹ + 18 * |predictionP row| *
            (|switchMinimizer row N Y W| / B) := by positivity
        calc
          _ ≤ M * (1 / 4 * (((6 * (|switchMinimizer row N Y W| / B) +
            18 * |predictionP row| * ρ⁻¹) +
            (6 * ρ⁻¹ + 18 * |predictionP row| * (|switchMinimizer row N Y W| / B))) *
            ‖u‖)) := by
              apply mul_le_mul_of_nonneg_left _ hM
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
              exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hcross) (norm_nonneg _)
          _ = _ := by ring
  · have hz : (2 : ℝ) ≤ (1 / 4 : ℝ) * switchMinimum row N Y W := by linarith [lt_of_not_ge hs]
    have hS0 : switchS row N i j = 0 := ite_eq_right hs
    rw [hS0, swi_se_deriv_of_two_le hχ hz]
    simp

end RieszChaos.ProofsB
