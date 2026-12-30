module

public import RieszChaos.ProofsB.S1.Results

/-!
# Uniform form of the S1 pointwise bracket bound

The S1 proof of `predictionQ_norm_le_bracket` constructs the constant
`(1 + 2 P_row C_chi) * 3^(1+alpha)` where `C_chi` bounds
`deriv (smoothExtend chi)`.  We expose that explicit uniform constant,
independent of `N` and `lval`, so that the S1 input `q_norm` of
`PredictionInputs` can be discharged.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

lemma predictionQ_norm_le_transition_fixed
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ)
    (hCχ : ∀ r : ℝ, |deriv (smoothExtend χ) r| ≤ Cχ)
    {Y W : Pos}
    (hBY : predictionRadius row N lval W ≤ ‖Y‖)
    (hY2B : ‖Y‖ ≤ 2 * predictionRadius row N lval W) :
    ‖predictionQ α χ row N lval Y W‖ ≤
      ((1 + 2 * predictionP row * Cχ) * (3 : ℝ) ^ (1 + α)) *
        predictionRadius row N lval W *
        (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
  have hp_pos : 0 < predictionP row := predictionP_pos_s1 hd
  have hαpos : 0 < α := hα.pos
  have hCnonneg : 0 ≤ (1 + 2 * predictionP row * Cχ) * (3 : ℝ) ^ (1 + α) := by
    have h1 : 0 ≤ 1 + 2 * predictionP row * Cχ := by nlinarith
    exact mul_nonneg h1 (Real.rpow_nonneg (by norm_num) _)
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


/-- Uniform-in-`N,lval,row` version of the S1 bracket bound, with the
explicit constant built from the smooth cutoff derivative bound. -/
lemma predictionQ_norm_le_bracket_uniform {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (row : ScalesRow), IsSignScaleRow row → ∀ {N : ℕ}, 1 ≤ N →
        ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ Y W : Pos,
          ‖predictionQ α χ row N lval Y W‖ ≤
            C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_deriv_smoothExtend hχ
  have hαpos : 0 < α := hα.pos
  let ctr : ScalesRow → ℝ := fun row =>
    (1 + 2 * predictionP row * Cχ) * (3 : ℝ) ^ (1 + α)
  have hctr_sign_nonneg : ∀ row : ScalesRow, IsSignScaleRow row → 0 ≤ ctr row := by
    intro row hrow
    have hd : (row.d : ℝ) < 1 := by
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
    have h1 : 0 ≤ 1 + 2 * predictionP row * Cχ := by
      nlinarith [hPpos, hCχ0]
    exact mul_nonneg h1 (Real.rpow_nonneg (by norm_num) _)
  have hctr_sub0 : 0 ≤ ctr scalesRowSubcritical :=
    hctr_sign_nonneg scalesRowSubcritical (Or.inl rfl)
  have hctr_coul0 : 0 ≤ ctr scalesRowCoulomb :=
    hctr_sign_nonneg scalesRowCoulomb (Or.inr rfl)
  let C : ℝ := max (max (ctr scalesRowSubcritical) (ctr scalesRowCoulomb))
    (max 1 ((2 : ℝ) ^ α))
  have hC0 : 0 ≤ C := by
    have hA0 : 0 ≤ max (ctr scalesRowSubcritical) (ctr scalesRowCoulomb) :=
      le_trans hctr_sub0 (le_max_left _ _)
    have hB0 : 0 ≤ max (1 : ℝ) ((2 : ℝ) ^ α) :=
      le_trans zero_le_one (le_max_left _ _)
    exact le_trans hA0 (le_max_left _ _)
  refine ⟨C, hC0, ?_⟩
  intro row hrow N hN lval hl hlh Y W
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hCtr_le : ctr row ≤ C := by
    rcases hrow with rfl | rfl
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hBpos : 0 < predictionRadius row N lval W :=
    predictionRadius_pos row hN hl W
  have hLpos : 0 < predictionRadius row N lval W + ‖Y‖ := by positivity
  by_cases hYB : ‖Y‖ ≤ predictionRadius row N lval W
  · rw [predictionQ_eq_zero_of_norm_le hχ row hN hl Y W hYB, norm_zero]
    exact mul_nonneg hC0 (Real.rpow_nonneg hLpos.le _)
  · have hBY : predictionRadius row N lval W ≤ ‖Y‖ :=
      le_of_lt (lt_of_not_ge hYB)
    have hYne : Y ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hBY
      linarith
    by_cases h2 : 2 * predictionRadius row N lval W ≤ ‖Y‖
    · rw [predictionQ_eq_rieszKernel_of_two_mul_le hχ row hN hl Y W h2,
        norm_rieszKernel α hYne]
      have hile := norm_to_bracket_bound hαpos hBpos h2
      have hCpow : (2 : ℝ) ^ α ≤ C := by
        dsimp [C]
        exact le_trans (le_max_right 1 ((2 : ℝ) ^ α)) (le_max_right _ _)
      have hpownn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
        Real.rpow_nonneg hLpos.le _
      exact le_trans hile (mul_le_mul_of_nonneg_right hCpow hpownn)
    · have hY2B : ‖Y‖ ≤ 2 * predictionRadius row N lval W :=
        le_of_lt (lt_of_not_ge h2)
      have htr := predictionQ_norm_le_transition_fixed hα hχ row hd hN hl hlh
        hCχ0 hCχ hBY hY2B
      have hBsharp : predictionRadius row N lval W *
            (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
            (predictionRadius row N lval W + ‖Y‖) ^ (-α) := by
        calc predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))
            ≤ (predictionRadius row N lval W + ‖Y‖) *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
                apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLpos.le _)
                linarith
          _ = (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
                rpow_mul_neg_one_sub hLpos hαpos
      have hBsharp_nn : 0 ≤ predictionRadius row N lval W *
          (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
        mul_nonneg hBpos.le (Real.rpow_nonneg hLpos.le _)
      have hmul : ctr row * (predictionRadius row N lval W *
            (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) ≤
          C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) :=
        mul_le_mul hCtr_le hBsharp hBsharp_nn hC0
      calc ‖predictionQ α χ row N lval Y W‖
          ≤ ctr row * predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := htr
        _ = ctr row * (predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) := by ring
        _ ≤ C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := hmul

end RieszChaos
