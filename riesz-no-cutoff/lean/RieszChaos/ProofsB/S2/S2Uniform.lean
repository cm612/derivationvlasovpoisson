module

public import RieszChaos.ProofsB.S1.Pointwise
public import RieszChaos.ProofsB.S2.S2Defs
public import RieszChaos.ProofsB.S2.S2Scale

/-!
# Uniform pointwise bounds for `Q_l` with constants independent of `N` and `lval`

These restate the transition and bracket bounds of `S1.Pointwise` with the
existential constant placed before `N` and `lval`, so that the S2 targets can
use them uniformly over the two prediction radii.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

/-- Uniform transition bound `‖Q_l(Y,W)‖ ≤ C B_l (B_l + |Y|)^{-(1+α)}` on `B_l ≤ |Y| ≤ 2 B_l`. -/
lemma s2_predictionQ_transition_uniform {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N →
        ∀ (Y W : Pos),
          predictionRadius row N lval W ≤ ‖Y‖ →
          ‖Y‖ ≤ 2 * predictionRadius row N lval W →
          ‖predictionQ α χ row N lval Y W‖ ≤
            C * predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_deriv_smoothExtend hχ
  have hp_pos : 0 < predictionP row := predictionP_pos_s1 hd
  have hαpos : 0 < α := hα.pos
  have hCnonneg : 0 ≤ (1 + 2 * predictionP row * Cχ) * (3 : ℝ) ^ (1 + α) := by
    have h1 : 0 ≤ 1 + 2 * predictionP row * Cχ := by nlinarith
    exact mul_nonneg h1 (Real.rpow_nonneg (by norm_num) _)
  refine ⟨(1 + 2 * predictionP row * Cχ) * (3 : ℝ) ^ (1 + α), hCnonneg, ?_⟩
  intro N hN lval hl hlh Y W hBY hY2B
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hYpos : 0 < ‖Y‖ := lt_of_lt_of_le hBpos hBY
  have hYne : Y ≠ 0 := norm_pos_iff.mp hYpos
  have hKnorm : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) := norm_rieszKernel α hYne
  set r : ℝ := ‖Y‖ / predictionRadius row N lval W with hrdef
  have hFmem := smoothExtend_mem_Icc hχ r
  have ha_abs : |1 - smoothExtend χ r| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hFmem.1, hFmem.2]
  have hf_abs : |deriv (smoothExtend χ) r| ≤ Cχ := hCχ r
  have hgrad := predictionGradRadius_norm_mul_norm_le row hd hN hl hlh W
  have hcross1 : ‖crossPos (rieszKernel α Y) W‖ ≤ ‖rieszKernel α Y‖ * ‖W‖ :=
    norm_crossPos_le _ _
  have hcross2 : ‖crossPos (predictionGradRadius row N lval W)
      (crossPos (rieszKernel α Y) W)‖ ≤
      ‖predictionGradRadius row N lval W‖ * ‖crossPos (rieszKernel α Y) W‖ :=
    norm_crossPos_le _ _
  have hfirst : ‖(1 - smoothExtend χ r) • rieszKernel α Y‖ ≤ ‖rieszKernel α Y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ha_abs
  have hcoef_abs : |(1 / 2 : ℝ) * (deriv (smoothExtend χ) r *
      ‖Y‖ / predictionRadius row N lval W ^ 2)| =
      (1 / 2) * |deriv (smoothExtend χ) r| * ‖Y‖ / predictionRadius row N lval W ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_mul,
      abs_of_nonneg (norm_nonneg Y), abs_of_pos (pow_pos hBpos 2)]
    ring
  have hsecnd_norm : ‖((1 / 2 : ℝ) * (deriv (smoothExtend χ) r *
      ‖Y‖ / predictionRadius row N lval W ^ 2)) •
        crossPos (predictionGradRadius row N lval W)
          (crossPos (rieszKernel α Y) W)‖ ≤
      2 * (predictionP row * Cχ) * ‖rieszKernel α Y‖ := by
    rw [norm_smul, Real.norm_eq_abs, hcoef_abs]
    have h1 : ‖crossPos (predictionGradRadius row N lval W)
        (crossPos (rieszKernel α Y) W)‖ ≤ ‖predictionGradRadius row N lval W‖ *
          (‖rieszKernel α Y‖ * ‖W‖) := by
      calc _ ≤ ‖predictionGradRadius row N lval W‖ * ‖crossPos (rieszKernel α Y) W‖ := hcross2
        _ ≤ ‖predictionGradRadius row N lval W‖ * (‖rieszKernel α Y‖ * ‖W‖) := by
            gcongr
    have h2 : (1 / 2) * |deriv (smoothExtend χ) r| * ‖Y‖ /
        predictionRadius row N lval W ^ 2 *
          ‖crossPos (predictionGradRadius row N lval W)
            (crossPos (rieszKernel α Y) W)‖ ≤
        (1 / 2) * Cχ * ‖Y‖ / predictionRadius row N lval W ^ 2 *
          (‖predictionGradRadius row N lval W‖ * (‖rieszKernel α Y‖ * ‖W‖)) := by
      gcongr
    have h3 : (1 / 2) * Cχ * ‖Y‖ / predictionRadius row N lval W ^ 2 *
          (‖predictionGradRadius row N lval W‖ * (‖rieszKernel α Y‖ * ‖W‖)) ≤
        (1 / 2) * Cχ * ‖Y‖ / predictionRadius row N lval W ^ 2 *
          ((predictionP row * predictionRadius row N lval W) * ‖rieszKernel α Y‖) := by
      have hinner : ‖predictionGradRadius row N lval W‖ * (‖rieszKernel α Y‖ * ‖W‖) ≤
          (predictionP row * predictionRadius row N lval W) * ‖rieszKernel α Y‖ := by
        calc ‖predictionGradRadius row N lval W‖ * (‖rieszKernel α Y‖ * ‖W‖)
            = ‖rieszKernel α Y‖ * (‖predictionGradRadius row N lval W‖ * ‖W‖) := by ring
          _ ≤ ‖rieszKernel α Y‖ * (predictionP row * predictionRadius row N lval W) := by
              gcongr
          _ = (predictionP row * predictionRadius row N lval W) * ‖rieszKernel α Y‖ := by ring
      exact mul_le_mul_of_nonneg_left hinner (by positivity)
    have h4 : (1 / 2) * Cχ * ‖Y‖ / predictionRadius row N lval W ^ 2 *
          ((predictionP row * predictionRadius row N lval W) * ‖rieszKernel α Y‖) ≤
        2 * (predictionP row * Cχ) * ‖rieszKernel α Y‖ := by
      have hBne : predictionRadius row N lval W ≠ 0 := hBpos.ne'
      have hrle : ‖Y‖ / predictionRadius row N lval W ≤ 2 := by
        rw [div_le_iff₀ hBpos]
        exact hY2B
      have hKnonneg : 0 ≤ ‖rieszKernel α Y‖ := norm_nonneg _
      have hCprod : 0 ≤ Cχ * predictionP row := mul_nonneg hCχ0 hp_pos.le
      have hrewrite : (1 / 2) * Cχ * ‖Y‖ / predictionRadius row N lval W ^ 2 *
          ((predictionP row * predictionRadius row N lval W) * ‖rieszKernel α Y‖) =
          (1 / 2) * (Cχ * predictionP row) * (‖Y‖ / predictionRadius row N lval W) *
            ‖rieszKernel α Y‖ := by
        field_simp [hBne]
      rw [hrewrite]
      have hr_nonneg : 0 ≤ ‖Y‖ / predictionRadius row N lval W :=
        div_nonneg (norm_nonneg _) hBpos.le
      have hstep1 : (1 / 2) * (Cχ * predictionP row) *
          (‖Y‖ / predictionRadius row N lval W) * ‖rieszKernel α Y‖ ≤
          (1 / 2) * (Cχ * predictionP row) * 2 * ‖rieszKernel α Y‖ := by
        gcongr
      have hstep2 : (1 / 2) * (Cχ * predictionP row) * 2 * ‖rieszKernel α Y‖ ≤
          2 * (predictionP row * Cχ) * ‖rieszKernel α Y‖ := by
        have hcoef : (1 / 2) * (Cχ * predictionP row) * 2 ≤ 2 * (predictionP row * Cχ) := by
          nlinarith [hCprod]
        exact mul_le_mul_of_nonneg_right hcoef hKnonneg
      exact le_trans hstep1 hstep2
    linarith
  have htot : ‖(1 - smoothExtend χ r) • rieszKernel α Y +
      ((1 / 2 : ℝ) * (deriv (smoothExtend χ) r * ‖Y‖ /
        predictionRadius row N lval W ^ 2)) •
        crossPos (predictionGradRadius row N lval W)
          (crossPos (rieszKernel α Y) W)‖ ≤
      (1 + 2 * (predictionP row * Cχ)) * ‖Y‖ ^ (-α) := by
    have htri := norm_add_le
      ((1 - smoothExtend χ r) • rieszKernel α Y)
      (((1 / 2 : ℝ) * (deriv (smoothExtend χ) r * ‖Y‖ /
        predictionRadius row N lval W ^ 2)) •
        crossPos (predictionGradRadius row N lval W)
          (crossPos (rieszKernel α Y) W))
    calc _ ≤ ‖(1 - smoothExtend χ r) • rieszKernel α Y‖ +
          ‖((1 / 2 : ℝ) * (deriv (smoothExtend χ) r * ‖Y‖ /
            predictionRadius row N lval W ^ 2)) •
            crossPos (predictionGradRadius row N lval W)
              (crossPos (rieszKernel α Y) W)‖ := htri
      _ ≤ ‖rieszKernel α Y‖ + 2 * (predictionP row * Cχ) * ‖rieszKernel α Y‖ :=
          add_le_add hfirst hsecnd_norm
      _ = (1 + 2 * (predictionP row * Cχ)) * ‖rieszKernel α Y‖ := by ring
      _ = (1 + 2 * (predictionP row * Cχ)) * ‖Y‖ ^ (-α) := by rw [hKnorm]
  have hsharp := norm_to_sharp_bound hαpos hBpos hBY hY2B
  have hCnonneg' : 0 ≤ 1 + 2 * (predictionP row * Cχ) := by
    have h1 : 0 ≤ Cχ * predictionP row := mul_nonneg hCχ0 hp_pos.le
    nlinarith
  rw [predictionQ_eq_explicit hχ row hN hl Y W]
  calc ‖(1 - smoothExtend χ (‖Y‖ / predictionRadius row N lval W)) • rieszKernel α Y +
        ((1 / 2 : ℝ) * (deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval W) *
          ‖Y‖ / predictionRadius row N lval W ^ 2)) •
          crossPos (predictionGradRadius row N lval W)
            (crossPos (rieszKernel α Y) W)‖
      ≤ (1 + 2 * (predictionP row * Cχ)) * ‖Y‖ ^ (-α) := by
        simpa [r] using htot
    _ ≤ (1 + 2 * (predictionP row * Cχ)) *
          ((3 : ℝ) ^ (1 + α) *
            (predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)))) := by
        gcongr
    _ = (((1 + 2 * predictionP row * Cχ) * (3 : ℝ) ^ (1 + α)) *
          predictionRadius row N lval W) *
          (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by ring

/-- Uniform bracket bound `‖Q_l(Y,W)‖ ≤ C (B_l + |Y|)^{-α}`. -/
lemma s2_predictionQ_bracket_uniform {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N →
        ∀ (Y W : Pos),
          ‖predictionQ α χ row N lval Y W‖ ≤
            C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := by
  obtain ⟨Ctr, hCtr0, hCtr⟩ := s2_predictionQ_transition_uniform hα hχ row hd
  have h2pow_nn : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  let C : ℝ := max (max Ctr 1) ((2 : ℝ) ^ α)
  have hC0 : 0 ≤ C := le_trans hCtr0 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC0, ?_⟩
  intro N hN lval hl hlh Y W
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hLpos : 0 < predictionRadius row N lval W + ‖Y‖ := by positivity
  by_cases hYB : ‖Y‖ ≤ predictionRadius row N lval W
  · rw [predictionQ_eq_zero_of_norm_le hχ row hN hl Y W hYB, norm_zero]
    exact mul_nonneg hC0 (Real.rpow_nonneg hLpos.le _)
  · have hBY : predictionRadius row N lval W ≤ ‖Y‖ := le_of_lt (lt_of_not_ge hYB)
    by_cases h2 : 2 * predictionRadius row N lval W ≤ ‖Y‖
    · have hYne : Y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h2
        linarith [hBpos]
      rw [predictionQ_eq_rieszKernel_of_two_mul_le hχ row hN hl Y W h2,
        norm_rieszKernel α hYne]
      have hle := norm_to_bracket_bound hα.pos hBpos h2
      calc ‖Y‖ ^ (-α) ≤ (2 : ℝ) ^ α *
            (predictionRadius row N lval W + ‖Y‖) ^ (-α) := hle
        _ ≤ C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := by
            gcongr
            exact le_max_right _ _
    · have hY2B : ‖Y‖ ≤ 2 * predictionRadius row N lval W := le_of_lt (lt_of_not_ge h2)
      have hsharp := hCtr hN hl hlh Y W hBY hY2B
      have hLle : predictionRadius row N lval W ≤
          predictionRadius row N lval W + ‖Y‖ := by linarith
      have hpownn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
        Real.rpow_nonneg hLpos.le _
      have hBtoL : predictionRadius row N lval W *
          (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
          (predictionRadius row N lval W + ‖Y‖) ^ (-α) := by
        calc predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))
            ≤ (predictionRadius row N lval W + ‖Y‖) *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
              mul_le_mul_of_nonneg_right hLle hpownn
          _ = (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
              rpow_mul_neg_one_sub hLpos hα.pos
      have hLpow_nn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
        Real.rpow_nonneg hLpos.le _
      calc ‖predictionQ α χ row N lval Y W‖
          ≤ Ctr * predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := hsharp
        _ = Ctr * (predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) := by ring
        _ ≤ Ctr * (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
            mul_le_mul_of_nonneg_left hBtoL hCtr0
        _ ≤ C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := by
            gcongr
            exact le_trans (le_max_left _ _) (le_max_left _ _)

end RieszChaos
