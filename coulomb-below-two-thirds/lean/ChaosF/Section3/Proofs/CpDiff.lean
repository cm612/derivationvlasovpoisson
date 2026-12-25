module

public import ChaosF.Section3.Proofs.CpHessA
public import ChaosF.Section3.Proofs.CpTransB

/-! # Part F, Section 3: the x-Lipschitz bound of the velocity derivative of `cp_g` (FILE CpDiff,
prefix `cp_`, theorem `cp_t6`)

For one term, `Δ = be_x ⟪G_x, J⟫ − be_{x'} ⟪G_{x'}, J⟫ = A − B` with
`A = be_x ⟪G_x − G_{x'}, J⟫` (weight at `x`, bound `h1`) and
`B = (be_{x'} − be_x) ⟪G_{x'}, J⟫` (weight difference, bound `h3`). Summing over the boxes of the
active slab gives `cp_Qp` and `mx_be_pack`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The Lipschitz bound of `mx_G` in the position, with a nonnegative constant and the logarithm
bounded by `Λ`. -/
lemma cp_Gd : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε R Λ : ℝ), 0 < ε → 1 + Real.log (2 + 2 * R / ε) ≤ Λ →
    ∀ y y' : Pos, ‖y‖ ≤ R → ‖y'‖ ≤ R →
      ‖mx_G ε y - mx_G ε y'‖ ≤ C * Λ * ‖y - y'‖ / (ε + ‖y‖) := by
  obtain ⟨C, hC⟩ := mx_G_diff
  refine ⟨max C 0, le_max_right _ _, fun ε R Λ hε hΛ y y' hy hy' => ?_⟩
  have hR : 0 ≤ (‖y‖ + ‖y'‖) / ε := div_nonneg (by linarith [norm_nonneg y, norm_nonneg y']) hε.le
  have hlog : Real.log (1 + (‖y‖ + ‖y'‖) / ε) ≤ Real.log (2 + 2 * R / ε) := by
    apply Real.log_le_log (by linarith)
    have : (‖y‖ + ‖y'‖) / ε ≤ 2 * R / ε :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    have h2 : 2 * R / ε = 2 * R / ε := rfl
    linarith
  have hL0 : 0 ≤ 1 + Real.log (1 + (‖y‖ + ‖y'‖) / ε) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hL : 1 + Real.log (1 + (‖y‖ + ‖y'‖) / ε) ≤ Λ := by linarith
  have hd : 0 ≤ ‖y - y'‖ := norm_nonneg _
  have hden : 0 < ε + ‖y‖ := by linarith [norm_nonneg y]
  refine (hC ε hε y y').trans ?_
  apply div_le_div_of_nonneg_right _ hden.le
  have h1 : C * (1 + Real.log (1 + (‖y‖ + ‖y'‖) / ε)) ≤ max C 0 * Λ :=
    mul_le_mul (le_max_left C 0) hL hL0 (le_max_right C 0)
  calc C * (1 + Real.log (1 + (‖y‖ + ‖y'‖) / ε)) * ‖y - y'‖
      ≤ max C 0 * Λ * ‖y - y'‖ := mul_le_mul_of_nonneg_right h1 hd
    _ = max C 0 * Λ * ‖y - y'‖ := rfl

/-- Difference of the centres: `cp_c x' − cp_c x = ((aw)⁻¹(x' − x), 0)`, of norm `≤ (aw)⁻¹‖x − x'‖`. -/
lemma cp_c_sub_norm {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (e : cp_Lat) (x x' : Pos) :
    ‖cp_c a w e x' - cp_c a w e x‖ = (a * w)⁻¹ * ‖x - x'‖ := by
  have hδ : cp_c a w e x' - cp_c a w e x = ((a * w)⁻¹ • (x' - x), (0 : Pos)) := by
    unfold cp_c
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, smul_sub]
      module
    · simp
  rw [hδ, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, norm_sub_rev,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 (mul_pos ha hw))]

/-- One term of the difference of `cp_g` at `x` and `x'`, its velocity derivative. -/
theorem cp_t6_term : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U w a σ u R2 Λ : ℝ) (e : cp_Lat) (x x' X V' y : Pos),
    0 < ε → 0 < a → 0 < w → w ≤ U → 0 ≤ u - σ → u - σ ≤ a → 1 + Real.log (2 + 2 * R2 / ε) ≤ Λ →
    ‖x - X‖ ≤ R2 → ‖x' - X‖ ≤ R2 →
    ‖iteratedFDeriv ℝ 1 (fun v => cp_be a w σ u e x v * inner ℝ (mx_G ε (x - X)) (mx_J U (v - V'))
        - cp_be a w σ u e x' v * inner ℝ (mx_G ε (x' - X)) (mx_J U (v - V'))) y‖ ≤
      C * Λ * ‖x - x'‖ * (cp_be a w σ u e x y / ((ε + ‖x - X‖) * (U * w)) +
        (cp_be a w σ u e x y + cp_be a w σ u e x' y) / (a * U * w ^ 2)) := by
  obtain ⟨C1, hC10, hC1⟩ := ch_h1
  obtain ⟨C3, hC30, hC3⟩ := ch_h3
  obtain ⟨CG, hCG0, hCG⟩ := cp_Gd
  obtain ⟨Cb, hCb0, hCb⟩ := cp_be_const
  refine ⟨C1 * CG + C3, by positivity, fun ε U w a σ u R2 Λ e x x' X V' y hε ha hw hwU h0 h1
    hΛ hX hX' => ?_⟩
  have hU : 0 < U := lt_of_lt_of_le hw hwU
  have hR2 : 0 ≤ R2 := le_trans (norm_nonneg _) hX
  have hΛ0 : 0 ≤ Λ := by
    have h2 : 0 ≤ 2 * R2 / ε := div_nonneg (by linarith) hε.le
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 2 * R2 / ε by linarith)
    linarith
  have hρU : U ≤ ch_rho U V' y := by
    unfold ch_rho
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hP := cp_P_norm ha hw h0 h1
  have hbe : ∀ z : Pos, 0 ≤ cp_be a w σ u e x z := fun z => by rw [cp_be_eq]; exact (mx_be_pos _).le
  have hbe' : ∀ z : Pos, 0 ≤ cp_be a w σ u e x' z := fun z => by rw [cp_be_eq]; exact (mx_be_pos _).le
  set G1 := mx_G ε (x - X) with hG1
  set G2 := mx_G ε (x' - X) with hG2def
  set n := ‖x - x'‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hD : 0 < ε + ‖x - X‖ := by linarith [norm_nonneg (x - X)]
  have hG12 : ‖G1 - G2‖ ≤ CG * Λ * n / (ε + ‖x - X‖) := by
    have := hCG ε R2 Λ hε hΛ (x - X) (x' - X) hX hX'
    rwa [sub_sub_sub_cancel_right] at this
  have hG2 : ‖G2‖ ≤ Λ := by
    have := cp_G_le hε (x' - X) (2 * R2) (by linarith [norm_nonneg (x - X)])
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + 2 * R2 / ε by
      have h2 : 0 ≤ 2 * R2 / ε := div_nonneg (by linarith) hε.le
      linarith)]
  -- the splitting Δ = A − B
  have hsplit : (fun v => cp_be a w σ u e x v * inner ℝ G1 (mx_J U (v - V')) -
      cp_be a w σ u e x' v * inner ℝ G2 (mx_J U (v - V'))) =
      (fun v => cp_be a w σ u e x v * inner ℝ (G1 - G2) (mx_J U (v - V'))) -
      (fun v => (cp_be a w σ u e x' v - cp_be a w σ u e x v) * inner ℝ G2 (mx_J U (v - V'))) := by
    funext v; simp only [Pi.sub_apply, inner_sub_left]; ring
  have hAc : ContDiff ℝ (⊤ : ℕ∞) (fun v => cp_be a w σ u e x v * inner ℝ (G1 - G2) (mx_J U (v - V'))) :=
    (cp_be_contDiff a w σ u e x).mul (cp_inner_contDiff hU.ne' _ _)
  have hBc : ContDiff ℝ (⊤ : ℕ∞) (fun v => (cp_be a w σ u e x' v - cp_be a w σ u e x v) *
      inner ℝ G2 (mx_J U (v - V'))) :=
    ((cp_be_contDiff a w σ u e x').sub (cp_be_contDiff a w σ u e x)).mul (cp_inner_contDiff hU.ne' _ _)
  rw [hsplit, iteratedFDeriv_sub_apply (i := 1) (hAc.contDiffAt.of_le (by exact_mod_cast le_top))
    (hBc.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_sub_le _ _).trans ?_
  -- piece A: weight at x, constant vector G1 − G2 (h1)
  have hA1 : ‖iteratedFDeriv ℝ 1 (fun v => cp_be a w σ u e x v * inner ℝ (G1 - G2) (mx_J U (v - V'))) y‖ ≤
      (C1 * CG) * Λ * ‖x - x'‖ * (cp_be a w σ u e x y / ((ε + ‖x - X‖) * (U * w))) := by
    have hfun : (fun v => cp_be a w σ u e x v * inner ℝ (G1 - G2) (mx_J U (v - V'))) =
        (fun v => mx_be (cp_P a w σ u v + cp_c a w e x) * inner ℝ (G1 - G2) (mx_J U (v - V'))) :=
      funext fun v => by rw [cp_be_eq]
    rw [hfun]
    refine (hC1 U w (cp_P a w σ u) (cp_c a w e x) (G1 - G2) V' y 1 hw hwU hP (by norm_num)).trans ?_
    rw [← cp_be_eq, pow_one]
    have hρpos : 0 < U * w := mul_pos hU hw
    calc C1 * ‖G1 - G2‖ * cp_be a w σ u e x y / (ch_rho U V' y * w)
        ≤ C1 * ‖G1 - G2‖ * cp_be a w σ u e x y / (U * w) := by
          apply div_le_div_of_nonneg_left _ hρpos (mul_le_mul_of_nonneg_right hρU hw.le)
          exact mul_nonneg (mul_nonneg hC10 (norm_nonneg _)) (hbe y)
      _ ≤ C1 * (CG * Λ * n / (ε + ‖x - X‖)) * cp_be a w σ u e x y / (U * w) := by
          apply div_le_div_of_nonneg_right _ hρpos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG12 hC10) (hbe y)
      _ = (C1 * CG) * Λ * ‖x - x'‖ * (cp_be a w σ u e x y / ((ε + ‖x - X‖) * (U * w))) := by
          rw [hn]; simp only [div_eq_mul_inv, mul_inv]; ring
  -- piece B: weight difference, constant vector G2 (h3)
  have hB1 : ‖iteratedFDeriv ℝ 1 (fun v => (cp_be a w σ u e x' v - cp_be a w σ u e x v) *
      inner ℝ G2 (mx_J U (v - V'))) y‖ ≤
      C3 * Λ * ‖x - x'‖ * ((cp_be a w σ u e x y + cp_be a w σ u e x' y) / (a * U * w ^ 2)) := by
    have hcc : ∀ v : Pos, cp_P a w σ u v + cp_c a w e x + (cp_c a w e x' - cp_c a w e x) =
        cp_P a w σ u v + cp_c a w e x' := fun v => by abel
    have hfun : (fun v => (cp_be a w σ u e x' v - cp_be a w σ u e x v) * inner ℝ G2 (mx_J U (v - V'))) =
        (fun v => (mx_be (cp_P a w σ u v + cp_c a w e x + (cp_c a w e x' - cp_c a w e x)) -
          mx_be (cp_P a w σ u v + cp_c a w e x)) * inner ℝ G2 (mx_J U (v - V'))) :=
      funext fun v => by rw [cp_be_eq, cp_be_eq, hcc v]
    rw [hfun]
    refine (hC3 U w (cp_P a w σ u) (cp_c a w e x) (cp_c a w e x' - cp_c a w e x) G2 V' y 1 hw hwU
      hP (by norm_num)).trans ?_
    have hyy : cp_P a w σ u y + cp_c a w e x + (cp_c a w e x' - cp_c a w e x) =
        cp_P a w σ u y + cp_c a w e x' := by abel
    rw [hyy, cp_c_sub_norm ha hw e x x', ← cp_be_eq, ← cp_be_eq, pow_one]
    have hρpos : 0 < U * w := mul_pos hU hw
    have hS0 : 0 ≤ cp_be a w σ u e x y + cp_be a w σ u e x' y := add_nonneg (hbe y) (hbe' y)
    have hX0 : 0 ≤ (a * w)⁻¹ * n := mul_nonneg (inv_nonneg.2 (mul_pos ha hw).le) hn0
    have hnum : C3 * ‖G2‖ * ((a * w)⁻¹ * n) * (cp_be a w σ u e x y + cp_be a w σ u e x' y) ≤
        C3 * Λ * ((a * w)⁻¹ * n) * (cp_be a w σ u e x y + cp_be a w σ u e x' y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG2 hC30) hX0) hS0
    calc C3 * ‖G2‖ * ((a * w)⁻¹ * n) * (cp_be a w σ u e x y + cp_be a w σ u e x' y) /
          (ch_rho U V' y * w)
        ≤ C3 * Λ * ((a * w)⁻¹ * n) * (cp_be a w σ u e x y + cp_be a w σ u e x' y) /
          (ch_rho U V' y * w) := div_le_div_of_nonneg_right hnum (mul_pos (ch_rho_pos hw hwU V' y) hw).le
      _ ≤ C3 * Λ * ((a * w)⁻¹ * n) * (cp_be a w σ u e x y + cp_be a w σ u e x' y) / (U * w) :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg hC30 (le_trans (norm_nonneg _) hG2))
            hX0) hS0) hρpos (mul_le_mul_of_nonneg_right hρU hw.le)
      _ = C3 * Λ * ‖x - x'‖ * ((cp_be a w σ u e x y + cp_be a w σ u e x' y) / (a * U * w ^ 2)) := by
          rw [hn]; field_simp
  -- assembling the two pieces
  have k1 : (C1 * CG) * Λ ≤ (C1 * CG + C3) * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ0
  have k2 : C3 * Λ ≤ (C1 * CG + C3) * Λ :=
    mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC10 hCG0]) hΛ0
  have hX0 : 0 ≤ cp_be a w σ u e x y / ((ε + ‖x - X‖) * (U * w)) :=
    div_nonneg (hbe y) (mul_nonneg hD.le (mul_pos hU hw).le)
  have hY0 : 0 ≤ (cp_be a w σ u e x y + cp_be a w σ u e x' y) / (a * U * w ^ 2) :=
    div_nonneg (add_nonneg (hbe y) (hbe' y)) (by positivity)
  calc _ ≤ (C1 * CG) * Λ * ‖x - x'‖ * (cp_be a w σ u e x y / ((ε + ‖x - X‖) * (U * w))) +
        C3 * Λ * ‖x - x'‖ * ((cp_be a w σ u e x y + cp_be a w σ u e x' y) / (a * U * w ^ 2)) :=
        add_le_add hA1 hB1
    _ ≤ (C1 * CG + C3) * Λ * ‖x - x'‖ * (cp_be a w σ u e x y / ((ε + ‖x - X‖) * (U * w))) +
        (C1 * CG + C3) * Λ * ‖x - x'‖ * ((cp_be a w σ u e x y + cp_be a w σ u e x' y) /
          (a * U * w ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 hn0) hX0)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k2 hn0) hY0)
    _ = _ := by ring

end ChaosF.Proofs
