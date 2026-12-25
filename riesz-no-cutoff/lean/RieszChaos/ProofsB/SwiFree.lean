module

public import RieszChaos.ProofsB.SwiGrad

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Derivative of the switch minimum along a characteristic `(Y + sW, W + s g)`: the free part
is `-2τ*/m²` by stationarity of the minimiser, and the remainder is bounded by the
velocity derivative of the quadratic (TeX 1508–1514, eq. `D₀`). -/
theorem swi_minimum_char_deriv (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (hθ1 : predictionTheta row N (signB row N) ≤ 1) (Y W g : Pos) :
    ∃ D : ℝ, HasDerivAt (fun s : ℝ => switchMinimum row N (Y + s • W) (W + s • g)) D 0 ∧
      |D + 2 * switchMinimizer row N Y W / signm row N ^ 2| ≤
        2 * |switchMinimizer row N Y W| * ‖Y + switchMinimizer row N Y W • W‖ * ‖g‖ /
          predictionRadius row N (signB row N) W ^ 2 +
        2 * |predictionP row| * ‖Y + switchMinimizer row N Y W • W‖ ^ 2 * ‖g‖ /
          (predictionRho row N (signB row N) W * predictionRadius row N (signB row N) W ^ 2) := by
  have hl : 0 < signB row N := swi_signB_pos row hN
  have hm : 0 < signm row N := swi_m_pos row hN
  set τ0 := switchMinimizer row N Y W with hτ0
  set e := Y + τ0 • W with he
  obtain ⟨DB, hDB, hDBb⟩ := swi_radius_line_deriv row hN hl hθ1 W g
  set B := predictionRadius row N (signB row N) W with hBdef
  set ρ := predictionRho row N (signB row N) W with hρdef
  have hBpos : 0 < B := predictionRadius_pos row hN hl W
  have hρpos : 0 < ρ := predictionRho_pos row N _ W (predictionTheta_pos row hN hl)
  -- stationarity of the minimiser: 2⟪e,W⟫/B² = -2τ*/m²
  have hτB : τ0 * (‖W‖ ^ 2 + B ^ 2 / signm row N ^ 2) = -⟪Y, W⟫_ℝ := by
    rw [hτ0]; unfold switchMinimizer
    rw [← hBdef]
    field_simp
  have hstat : 2 * ⟪e, W⟫_ℝ / B ^ 2 = -(2 * τ0 / signm row N ^ 2) := by
    have hexp : ⟪e, W⟫_ℝ = ⟪Y, W⟫_ℝ + τ0 * ‖W‖ ^ 2 := by
      rw [he, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h2 : ⟪e, W⟫_ℝ = -(τ0 * (B ^ 2 / signm row N ^ 2)) := by
      rw [hexp]
      linear_combination hτB
    rw [h2]
    field_simp
  have hH : HasDerivAt (fun s : ℝ => ‖(Y + s • W) + τ0 • (W + s • g)‖ ^ 2 /
      predictionRadius row N (signB row N) (W + s • g) ^ 2 + τ0 ^ 2 / signm row N ^ 2)
      ((2 * ⟪e, W + τ0 • g⟫_ℝ * B ^ 2 - ‖e‖ ^ 2 * (2 * B * DB)) / (B ^ 2) ^ 2) 0 := by
    have hn : HasDerivAt (fun s : ℝ => ‖(Y + s • W) + τ0 • (W + s • g)‖ ^ 2)
        (2 * ⟪e, W + τ0 • g⟫_ℝ) 0 := by
      have hfun : (fun s : ℝ => ‖(Y + s • W) + τ0 • (W + s • g)‖ ^ 2) =
          fun s : ℝ => ‖e + s • (W + τ0 • g)‖ ^ 2 := by
        funext s
        congr 2
        rw [he]; module
      rw [hfun]
      exact swi_norm_sq_line_deriv e (W + τ0 • g)
    have hb : HasDerivAt (fun s : ℝ => predictionRadius row N (signB row N) (W + s • g) ^ 2)
        (2 * B * DB) 0 := by
      have := hDB.pow 2
      convert this using 1
      simp [hBdef]
    have hd := (hn.div hb (by simpa [hBdef] using hBpos.ne')).add_const (τ0 ^ 2 / signm row N ^ 2)
    convert hd using 1
    simp only [zero_smul, add_zero]
    rw [← he]
  have hc := swi_minimum_contDiff row hN
  have hline : HasDerivAt (fun s : ℝ => ((Y + s • W, W + s • g) : Pos × Pos)) (W, g) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Y + s • W) W 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add Y
    have h2 : HasDerivAt (fun s : ℝ => W + s • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add W
    exact h1.prodMk h2
  have hGd : HasFDerivAt (fun q : Pos × Pos => switchMinimum row N q.1 q.2)
      (fderiv ℝ (fun q : Pos × Pos => switchMinimum row N q.1 q.2) (Y, W))
      (Y + (0 : ℝ) • W, W + (0 : ℝ) • g) := by
    rw [show (Y + (0 : ℝ) • W, W + (0 : ℝ) • g) = (Y, W) by simp]
    exact (hc.differentiable (by simp)) (Y, W) |>.hasFDerivAt
  have hFd := hGd.comp_hasDerivAt 0 hline
  have hle : ∀ s : ℝ, switchMinimum row N (Y + s • W) (W + s • g) ≤
      ‖(Y + s • W) + τ0 • (W + s • g)‖ ^ 2 /
        predictionRadius row N (signB row N) (W + s • g) ^ 2 + τ0 ^ 2 / signm row N ^ 2 :=
    fun s => swi_minimum_le_quadratic row hN (Y + s • W) (W + s • g) τ0
  have h0 : switchMinimum row N (Y + (0 : ℝ) • W) (W + (0 : ℝ) • g) =
      ‖(Y + (0 : ℝ) • W) + τ0 • (W + (0 : ℝ) • g)‖ ^ 2 /
        predictionRadius row N (signB row N) (W + (0 : ℝ) • g) ^ 2 + τ0 ^ 2 / signm row N ^ 2 := by
    simp only [zero_smul, add_zero]
    rfl
  have hmax : IsLocalMax (fun s : ℝ => switchMinimum row N (Y + s • W) (W + s • g) -
      (‖(Y + s • W) + τ0 • (W + s • g)‖ ^ 2 /
        predictionRadius row N (signB row N) (W + s • g) ^ 2 + τ0 ^ 2 / signm row N ^ 2)) 0 := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have := hle s
    simp only
    linarith [h0]
  have hsub := hmax.hasDerivAt_eq_zero (hFd.sub hH)
  have hFD : HasDerivAt (fun s : ℝ => switchMinimum row N (Y + s • W) (W + s • g))
      ((2 * ⟪e, W + τ0 • g⟫_ℝ * B ^ 2 - ‖e‖ ^ 2 * (2 * B * DB)) / (B ^ 2) ^ 2) 0 :=
    hFd.congr_deriv (by linarith)
  refine ⟨_, hFD, ?_⟩
  have hDform : (2 * ⟪e, W + τ0 • g⟫_ℝ * B ^ 2 - ‖e‖ ^ 2 * (2 * B * DB)) / (B ^ 2) ^ 2 +
      2 * τ0 / signm row N ^ 2 =
      2 * τ0 * ⟪e, g⟫_ℝ / B ^ 2 - 2 * ‖e‖ ^ 2 * DB / B ^ 3 := by
    have hsplit : (2 * ⟪e, W + τ0 • g⟫_ℝ * B ^ 2 - ‖e‖ ^ 2 * (2 * B * DB)) / (B ^ 2) ^ 2 =
        2 * ⟪e, W⟫_ℝ / B ^ 2 + 2 * τ0 * ⟪e, g⟫_ℝ / B ^ 2 - 2 * ‖e‖ ^ 2 * DB / B ^ 3 := by
      rw [inner_add_right, real_inner_smul_right]
      field_simp
    rw [hsplit]
    linear_combination hstat
  rw [hDform]
  have hB2 : (0 : ℝ) < B ^ 2 := by positivity
  have hB3 : (0 : ℝ) < B ^ 3 := by positivity
  have t1 : |2 * τ0 * ⟪e, g⟫_ℝ / B ^ 2| ≤ 2 * |τ0| * ‖e‖ * ‖g‖ / B ^ 2 := by
    calc |2 * τ0 * ⟪e, g⟫_ℝ / B ^ 2| = 2 * |τ0| * |⟪e, g⟫_ℝ| / B ^ 2 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hB2]
      _ ≤ 2 * |τ0| * (‖e‖ * ‖g‖) / B ^ 2 := by
          gcongr
          exact abs_real_inner_le_norm e g
      _ = 2 * |τ0| * ‖e‖ * ‖g‖ / B ^ 2 := by ring
  have t2 : |2 * ‖e‖ ^ 2 * DB / B ^ 3| ≤ 2 * |predictionP row| * ‖e‖ ^ 2 * ‖g‖ / (ρ * B ^ 2) := by
    calc |2 * ‖e‖ ^ 2 * DB / B ^ 3| = 2 * ‖e‖ ^ 2 * |DB| / B ^ 3 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖e‖ ^ 2), abs_of_pos hB3]
      _ ≤ 2 * ‖e‖ ^ 2 * (|predictionP row| * B * ‖g‖ / ρ) / B ^ 3 := by
          gcongr
      _ = 2 * |predictionP row| * ‖e‖ ^ 2 * ‖g‖ / (ρ * B ^ 2) := by
          field_simp
  have hsplit := abs_sub (2 * τ0 * ⟪e, g⟫_ℝ / B ^ 2) (2 * ‖e‖ ^ 2 * DB / B ^ 3)
  linarith [t1, t2, hsplit]

end RieszChaos.ProofsB
