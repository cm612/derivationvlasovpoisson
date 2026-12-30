module

public import RieszChaos.ProofsB.S1.CurlExplicit

/-!
# Pointwise bounds for `Q_l`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

lemma norm_crossPos_le (u v : Pos) : ‖crossPos u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖crossPos u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [crossPos_apply, Fin.sum_univ_three]
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

lemma rpow_neg_le_of_le_rpow {α B Y : ℝ} (_hα : 0 < α) (hB : 0 < B) (hBY : B ≤ Y) :
    Y ^ (-α) ≤ B ^ (-α) :=
  Real.rpow_le_rpow_of_nonpos hB hBY (by linarith)

lemma rpow_mul_neg_one_sub {x α : ℝ} (hx : 0 < x) (_hα : 0 < α) :
    x * x ^ (-(1 + α)) = x ^ (-α) := by
  calc x * x ^ (-(1 + α)) = x ^ (1 : ℝ) * x ^ (-(1 + α)) := by rw [Real.rpow_one]
    _ = x ^ ((1 : ℝ) + -(1 + α)) := by rw [Real.rpow_add hx]
    _ = x ^ (-α) := by congr 1; ring

lemma rpow_mul_neg {x a : ℝ} (hx : 0 < x) : x ^ a * x ^ (-a) = 1 := by
  rw [← Real.rpow_add hx]
  simp

lemma sharp_to_norm_bound {α B Y : ℝ} (hα : 0 < α) (hB : 0 < B) (hBY : B ≤ Y) :
    B * (B + Y) ^ (-(1 + α)) ≤ Y ^ (-α) := by
  have hYpos : 0 < Y := lt_of_lt_of_le hB hBY
  have hLY : Y ≤ B + Y := by linarith
  have hpow : (B + Y) ^ (-(1 + α)) ≤ Y ^ (-(1 + α)) :=
    Real.rpow_le_rpow_of_nonpos hYpos hLY (by linarith)
  have hmul : B * (B + Y) ^ (-(1 + α)) ≤ B * Y ^ (-(1 + α)) :=
    mul_le_mul_of_nonneg_left hpow hB.le
  calc B * (B + Y) ^ (-(1 + α)) ≤ B * Y ^ (-(1 + α)) := hmul
    _ = (B / Y) * Y ^ (-α) := by
        rw [show -(1 + α) = -1 + (-α) by ring, Real.rpow_add hYpos (-1) (-α),
          Real.rpow_neg_one]
        field_simp [hYpos.ne']
    _ ≤ 1 * Y ^ (-α) := by
        gcongr
        exact (div_le_one hYpos).mpr hBY
    _ = Y ^ (-α) := one_mul _

lemma norm_to_sharp_bound {α B Y : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hBY : B ≤ Y) (hY2B : Y ≤ 2 * B) :
    Y ^ (-α) ≤ (3 : ℝ) ^ (1 + α) * (B * (B + Y) ^ (-(1 + α))) := by
  have hYpos : 0 < Y := lt_of_lt_of_le hB hBY
  have hLpos : 0 < B + Y := by linarith
  have hYpow : Y ^ (-α) ≤ B ^ (-α) := rpow_neg_le_of_le_rpow hα hB hBY
  have hLle : B + Y ≤ 3 * B := by linarith
  have hpowle : (3 * B) ^ (-(1 + α)) ≤ (B + Y) ^ (-(1 + α)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hLle (by linarith)
  have hmul : (3 : ℝ) ^ (1 + α) * B * (3 * B) ^ (-(1 + α)) ≤
      (3 : ℝ) ^ (1 + α) * B * (B + Y) ^ (-(1 + α)) := by
    gcongr
  have heq : (3 : ℝ) ^ (1 + α) * B * (3 * B) ^ (-(1 + α)) = B ^ (-α) := by
    rw [Real.mul_rpow (by norm_num) hB.le]
    have h3 : (3 : ℝ) ^ (1 + α) * (3 : ℝ) ^ (-(1 + α)) = 1 :=
      rpow_mul_neg (by norm_num : (0 : ℝ) < 3)
    have hBpow : B * B ^ (-(1 + α)) = B ^ (-α) := rpow_mul_neg_one_sub hB hα
    calc (3 : ℝ) ^ (1 + α) * B * ((3 : ℝ) ^ (-(1 + α)) * B ^ (-(1 + α)))
        = ((3 : ℝ) ^ (1 + α) * (3 : ℝ) ^ (-(1 + α))) * (B * B ^ (-(1 + α))) := by ring
      _ = 1 * B ^ (-α) := by rw [h3, hBpow]
      _ = B ^ (-α) := one_mul _
  calc Y ^ (-α) ≤ B ^ (-α) := hYpow
    _ = (3 : ℝ) ^ (1 + α) * B * (3 * B) ^ (-(1 + α)) := heq.symm
    _ ≤ (3 : ℝ) ^ (1 + α) * (B * (B + Y) ^ (-(1 + α))) := by linarith

lemma norm_to_bracket_bound {α B Y : ℝ} (hα : 0 < α) (hB : 0 < B)
    (hY2B : 2 * B ≤ Y) :
    Y ^ (-α) ≤ (2 : ℝ) ^ α * (B + Y) ^ (-α) := by
  have hYpos : 0 < Y := by linarith
  have hLpos : 0 < B + Y := by linarith
  have hLle : B + Y ≤ 2 * Y := by linarith
  have hpowle : (2 * Y) ^ (-α) ≤ (B + Y) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hLle (by linarith)
  have heq : (2 : ℝ) ^ α * (2 * Y) ^ (-α) = Y ^ (-α) := by
    rw [Real.mul_rpow (by norm_num) hYpos.le]
    have h2 : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 :=
      rpow_mul_neg (by norm_num : (0 : ℝ) < 2)
    calc (2 : ℝ) ^ α * ((2 : ℝ) ^ (-α) * Y ^ (-α))
        = ((2 : ℝ) ^ α * (2 : ℝ) ^ (-α)) * Y ^ (-α) := by ring
      _ = Y ^ (-α) := by rw [h2, one_mul]
  calc Y ^ (-α) = (2 : ℝ) ^ α * (2 * Y) ^ (-α) := heq.symm
    _ ≤ (2 : ℝ) ^ α * (B + Y) ^ (-α) := by
        exact mul_le_mul_of_nonneg_left hpowle (by positivity)

/-- Pointwise size bound in the transition region `B_l ≤ |Y| ≤ 2 B_l`. -/
lemma predictionQ_norm_le_transition {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos),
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
  intro Y W hBY hY2B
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


/-- Global pointwise Riesz-kernel bound `‖Q_l(Y,W)‖ ≤ C |Y|^{-α}`. -/
lemma predictionQ_norm_le {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos),
      ‖predictionQ α χ row N lval Y W‖ ≤ C * ‖Y‖ ^ (-α) := by
  obtain ⟨Ctr, hCtr0, hCtr⟩ := predictionQ_norm_le_transition hα hχ row hd hN hl hlh
  refine ⟨max Ctr 1, by positivity, ?_⟩
  intro Y W
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  by_cases hYB : ‖Y‖ ≤ predictionRadius row N lval W
  · rw [predictionQ_eq_zero_of_norm_le hχ row hN hl Y W hYB, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg Y) _)
  · have hBY : predictionRadius row N lval W ≤ ‖Y‖ := le_of_lt (lt_of_not_ge hYB)
    by_cases h2 : 2 * predictionRadius row N lval W ≤ ‖Y‖
    · have hYne : Y ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h2
        linarith [hBpos]
      rw [predictionQ_eq_rieszKernel_of_two_mul_le hχ row hN hl Y W h2,
        norm_rieszKernel α hYne]
      have hpow0 : 0 ≤ ‖Y‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg Y) _
      calc ‖Y‖ ^ (-α) = 1 * ‖Y‖ ^ (-α) := by ring
        _ ≤ max Ctr 1 * ‖Y‖ ^ (-α) := by
            gcongr
            exact le_max_right _ _
    · have hY2B : ‖Y‖ ≤ 2 * predictionRadius row N lval W := le_of_lt (lt_of_not_ge h2)
      have hsharp := hCtr Y W hBY hY2B
      have hto := sharp_to_norm_bound hα.pos hBpos hBY
      have hpow0 : 0 ≤ ‖Y‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg Y) _
      calc ‖predictionQ α χ row N lval Y W‖
          ≤ Ctr * predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := hsharp
        _ = Ctr * (predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) := by ring
        _ ≤ Ctr * ‖Y‖ ^ (-α) := by
            exact mul_le_mul_of_nonneg_left hto hCtr0
        _ ≤ max Ctr 1 * ‖Y‖ ^ (-α) := by
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0

/-- Global bracket bound `‖Q_l(Y,W)‖ ≤ C (B_l + |Y|)^{-α}`. -/
lemma predictionQ_norm_le_bracket {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos),
      ‖predictionQ α χ row N lval Y W‖ ≤
        C * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := by
  obtain ⟨Ctr, hCtr0, hCtr⟩ := predictionQ_norm_le_transition hα hχ row hd hN hl hlh
  have h2pow_nn : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  let C : ℝ := max (max Ctr 1) ((2 : ℝ) ^ α)
  have hC0 : 0 ≤ C := le_trans hCtr0 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC0, ?_⟩
  intro Y W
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
      have hsharp := hCtr Y W hBY hY2B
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

/-- Difference bound `‖Q_l - K‖ ≤ C B_l (B_l + |Y|)^{-(1+α)}` for `B_l ≤ |Y|`. -/
lemma predictionQ_sub_rieszKernel_norm_le {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W : Pos),
      predictionRadius row N lval W ≤ ‖Y‖ →
      ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
        C * predictionRadius row N lval W *
          (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
  obtain ⟨Ctr, hCtr0, hCtr⟩ := predictionQ_norm_le_transition hα hχ row hd hN hl hlh
  have h3nn : 0 ≤ (3 : ℝ) ^ (1 + α) := Real.rpow_nonneg (by norm_num) _
  let C : ℝ := Ctr + (3 : ℝ) ^ (1 + α)
  have hC0 : 0 ≤ C := add_nonneg hCtr0 h3nn
  refine ⟨C, hC0, ?_⟩
  intro Y W hBY
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hLpos : 0 < predictionRadius row N lval W + ‖Y‖ := by positivity
  have hpownn : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
    Real.rpow_nonneg hLpos.le _
  by_cases h2 : 2 * predictionRadius row N lval W ≤ ‖Y‖
  · rw [predictionQ_eq_rieszKernel_of_two_mul_le hχ row hN hl Y W h2, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC0 hBpos.le) hpownn
  · have hY2B : ‖Y‖ ≤ 2 * predictionRadius row N lval W := le_of_lt (lt_of_not_ge h2)
    have hYne : Y ≠ 0 := by
      intro h0
      have hBY0 : predictionRadius row N lval W ≤ 0 := by simpa [h0] using hBY
      linarith [hBpos]
    have hsharp := hCtr Y W hBY hY2B
    have hK := norm_rieszKernel α hYne
    have hKn := norm_to_sharp_bound hα.pos hBpos hBY hY2B
    have htri : ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
        ‖predictionQ α χ row N lval Y W‖ + ‖rieszKernel α Y‖ := norm_sub_le _ _
    calc ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖
        ≤ ‖predictionQ α χ row N lval Y W‖ + ‖rieszKernel α Y‖ := htri
      _ ≤ Ctr * predictionRadius row N lval W *
            (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) + ‖Y‖ ^ (-α) := by
          rw [hK]
          exact add_le_add hsharp le_rfl
      _ ≤ Ctr * predictionRadius row N lval W *
            (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) +
          (3 : ℝ) ^ (1 + α) *
            (predictionRadius row N lval W *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) := by
          exact add_le_add le_rfl hKn
      _ = (Ctr + (3 : ℝ) ^ (1 + α)) * predictionRadius row N lval W *
            (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by ring

end RieszChaos
