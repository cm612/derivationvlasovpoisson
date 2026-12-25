module

public import RieszChaos.ProofsB.S11Defs
public import RieszChaos.ProofsB.S11Scale
public import RieszChaos.ProofsB.N2Deriv.N2DerivMain

/-!
# S11: the deterministic derivative bound on `𝒯 L_{ij}` (TeX 1676--1680)

This file proves the deterministic estimate used in `S11Pair.lean`: for
offsets `u ∈ (0, h]`, on the support of the predicted force, the transport
derivative `predictionLT` of the pair multiplier is bounded by
`C (u k_3 + k_2)` times the variations of the two tested endpoints.
It is derived from `BaseProfile`, `SmoothCutoff`, `IsSignScaleRow` and the
Riesz exponent hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Elementary norm comparisons -/

lemma phaseDist_le_norm_add (z z' : Phase) :
    phaseDist z z' ≤ ‖position z - position z'‖ + ‖velocity z - velocity z'‖ := by
  unfold phaseDist phaseNorm phaseNormSq
  have hsub : z - z' = (position z - position z', velocity z - velocity z') := rfl
  rw [hsub]
  have ha : 0 ≤ ‖position z - position z'‖ := norm_nonneg _
  have hb : 0 ≤ ‖velocity z - velocity z'‖ := norm_nonneg _
  have hsq : ‖position z - position z'‖ ^ 2 +
      ‖velocity z - velocity z'‖ ^ 2 ≤ (‖position z - position z'‖ +
        ‖velocity z - velocity z'‖) ^ 2 := by
    nlinarith [mul_nonneg ha hb]
  exact (Real.sqrt_le_sqrt hsq).trans (by
    rw [Real.sqrt_sq (add_nonneg ha hb)])

lemma phase_norm_le_position_add_velocity (z : Phase) :
    ‖z‖ ≤ ‖position z‖ + ‖velocity z‖ := by
  have h1 : ‖z‖ ≤ phaseNorm z := (RieszChaos.Proofs.rk_norm_le_phaseNorm z).1
  have h2 : phaseNorm z ≤ ‖position z‖ + ‖velocity z‖ := by
    have h := phaseDist_le_norm_add z 0
    simpa [phaseDist, position, velocity] using h
  exact h1.trans h2

lemma position_le_mul_variationSize {w : Phase} {u : ℝ} (hu : 0 < u) :
    ‖position w‖ ≤ u * variationSize w u := by
  unfold variationSize
  have hx : u * (‖position w‖ / u) = ‖position w‖ := by
    field_simp [hu.ne']
  have hvel : 0 ≤ u * ‖velocity w‖ := mul_nonneg hu.le (norm_nonneg _)
  calc ‖position w‖ = u * (‖position w‖ / u) := hx.symm
    _ ≤ u * (‖position w‖ / u) + u * ‖velocity w‖ := by linarith
    _ = u * (‖velocity w‖ + ‖position w‖ / u) := by ring

lemma phase_norm_le_two_mul_variationSize {w : Phase} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ‖w‖ ≤ 2 * variationSize w u := by
  calc ‖w‖ ≤ ‖position w‖ + ‖velocity w‖ := phase_norm_le_position_add_velocity w
    _ ≤ u * variationSize w u + variationSize w u := by
          have hvel : ‖velocity w‖ ≤ variationSize w u := by
            unfold variationSize
            have hx : 0 ≤ ‖position w‖ / u := div_nonneg (norm_nonneg _) hu0.le
            linarith
          exact add_le_add (position_le_mul_variationSize hu0) hvel
    _ ≤ 1 * variationSize w u + variationSize w u := by
          have hv0 : 0 ≤ variationSize w u := by
            unfold variationSize
            exact add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hu0.le)
          nlinarith
    _ = 2 * variationSize w u := by ring

/-! ## The predicted force as a raw annular kernel -/

lemma predictionForce_eq_rawKernelFun {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    predictionForce α χ row N =
      fun Y : Pos => RieszChaos.N2.rawKernelFun α χ (signRstar row N)
        (signA row N) (signW row N)
        (Y, (3 * signW row N) • sureBasis 0) := by
  funext Y
  have hw : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
  have hnorm : ‖(3 * signW row N) • sureBasis 0‖ = 3 * signW row N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp [sureBasis]
  have hchi : χ (‖(3 * signW row N) • sureBasis 0‖ / signW row N) = 0 := by
    have h3 : ‖(3 * signW row N) • sureBasis 0‖ / signW row N = 3 := by
      rw [hnorm]
      field_simp [hw.ne']
    rw [h3]
    exact hχ.eq_zero 3 (by norm_num)
  unfold predictionForce RieszChaos.N2.rawKernelFun RieszChaos.N2.cutFactor
  rw [hchi]
  simp

lemma differentiableAt_predictionForce {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) (Y : Pos) :
    DifferentiableAt ℝ (predictionForce α χ row N) Y := by
  have hR : 0 < signRstar row N := lengthScale_pos (row.Rstar : ℝ) hN
  have ha : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hw : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
  have haR : signA row N ≤ signRstar row N := signA_le_signRstar' row hrow hN
  have h := RieszChaos.N2.rawKernelFun_differentiableAt (α := α) hχ hR ha hw haR
    Y ((3 * signW row N) • sureBasis 0)
  rw [predictionForce_eq_rawKernelFun (α := α) hχ hrow hN]
  have hinner : DifferentiableAt ℝ
      (fun Y' : Pos => (Y', (3 * signW row N) • sureBasis 0)) Y :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  simpa [Function.comp_def] using h.comp Y hinner

lemma norm_predictionForce_le_k2 {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : signA row N + 2 * signRstar row N ≤ 1) (Y : Pos) :
    ‖predictionForce α χ row N Y‖ ≤ 4 * truncKernel row N 2 Y := by
  have ha : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hR : 0 < signRstar row N := lengthScale_pos (row.Rstar : ℝ) hN
  have haR : signA row N ≤ signRstar row N := signA_le_signRstar' row hrow hN
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hd1 : (row.d : ℝ) ≤ 1 := by linarith [hα.one_lt]
  have htr_nonneg : ∀ l : ℝ, 0 ≤ truncKernel row N l Y := by
    intro l
    unfold truncKernel
    split_ifs <;> positivity
  by_cases hY0 : Y = 0
  · subst hY0
    rw [predictionForce, rieszKernel_zero, smul_zero, norm_zero]
    exact mul_nonneg (by norm_num) (htr_nonneg 2)
  · have hrpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
    by_cases hle : ‖Y‖ ≤ 2 * signRstar row N
    · by_cases hlt : ‖Y‖ ≤ signA row N
      · have h1 : χ (‖Y‖ / signRstar row N) = 1 := by
          refine hχ.eq_one _ (by positivity) ?_
          rw [div_le_one hR]
          exact hlt.trans haR
        have h2 : χ (‖Y‖ / signA row N) = 1 := by
          refine hχ.eq_one _ (by positivity) ?_
          rw [div_le_one ha]
          exact hlt
        have hzero : χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N) = 0 := by
          rw [h1, h2, sub_self]
        rw [predictionForce, hzero, zero_smul, norm_zero]
        exact mul_nonneg (by norm_num) (htr_nonneg 2)
      · push Not at hlt
        have hcoef : |χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)| ≤ 1 := by
          have h1 := hχ.mem_Icc (div_nonneg (norm_nonneg Y) hR.le)
          have h2 := hχ.mem_Icc (div_nonneg (norm_nonneg Y) ha.le)
          exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        have hb1 : signA row N + ‖Y‖ ≤ 1 := by linarith
        have hb2 : 0 < signA row N + ‖Y‖ := by positivity
        have h2Rle1 : 2 * signRstar row N ≤ 1 := by linarith
        have hle1 : ‖Y‖ ≤ 1 := le_trans hle h2Rle1
        have hpow1 : ‖Y‖ ^ (-α) ≤ ‖Y‖ ^ (-2 + (row.d : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_ge hrpos hle1 ?_
          have : -2 + (row.d : ℝ) ≤ -α := by linarith
          linarith
        have hpow2 : ‖Y‖ ^ (-2 + (row.d : ℝ)) ≤
            (2 : ℝ) ^ (2 - (row.d : ℝ)) * (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) := by
          have hratio : signA row N + ‖Y‖ ≤ 2 * ‖Y‖ := by linarith
          have hpow := Real.rpow_le_rpow_of_nonpos hb2 hratio
            (by linarith : (-2 + (row.d : ℝ)) ≤ 0)
          have hmul : (2 * ‖Y‖) ^ (-2 + (row.d : ℝ)) =
              (2 : ℝ) ^ (-2 + (row.d : ℝ)) * ‖Y‖ ^ (-2 + (row.d : ℝ)) :=
            Real.mul_rpow (by norm_num) hrpos.le
          have h2p : (2 : ℝ) ^ (-2 + (row.d : ℝ)) = ((2 : ℝ) ^ (2 - (row.d : ℝ)))⁻¹ := by
            rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          have hpos2 : 0 < (2 : ℝ) ^ (2 - (row.d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
          calc ‖Y‖ ^ (-2 + (row.d : ℝ))
              = (2 : ℝ) ^ (2 - (row.d : ℝ)) *
                  (((2 : ℝ) ^ (2 - (row.d : ℝ)))⁻¹ * ‖Y‖ ^ (-2 + (row.d : ℝ))) := by
                  field_simp [hpos2.ne']
            _ ≤ (2 : ℝ) ^ (2 - (row.d : ℝ)) *
                  ((signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ hpos2.le
                  calc ((2 : ℝ) ^ (2 - (row.d : ℝ)))⁻¹ * ‖Y‖ ^ (-2 + (row.d : ℝ))
                      = (2 : ℝ) ^ (-2 + (row.d : ℝ)) * ‖Y‖ ^ (-2 + (row.d : ℝ)) := by
                          rw [h2p]
                    _ = (2 * ‖Y‖) ^ (-2 + (row.d : ℝ)) := hmul.symm
                    _ ≤ (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) := hpow
        have h2le4 : (2 : ℝ) ^ (2 - (row.d : ℝ)) ≤ 4 := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by linarith : 2 - (row.d : ℝ) ≤ 2)
          have h2eq : (2 : ℝ) ^ (2 : ℝ) = 4 := by
            rw [Real.rpow_two]; norm_num
          rwa [h2eq] at h
        have htr : truncKernel row N 2 Y = (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) := by
          unfold truncKernel
          rw [if_pos hle]
          ring
        have hK : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) := norm_rieszKernel α hY0
        calc ‖predictionForce α χ row N Y‖
            = |χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N)| * ‖rieszKernel α Y‖ := by
                rw [predictionForce, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖Y‖ ^ (-α) := by
                rw [hK]
                exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hrpos.le _)
          _ = ‖Y‖ ^ (-α) := one_mul _
          _ ≤ ‖Y‖ ^ (-2 + (row.d : ℝ)) := hpow1
          _ ≤ (2 : ℝ) ^ (2 - (row.d : ℝ)) *
                (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) := hpow2
          _ ≤ 4 * (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) := by
                exact mul_le_mul_of_nonneg_right h2le4
                  (Real.rpow_nonneg hb2.le _)
          _ = 4 * truncKernel row N 2 Y := by rw [htr]
    · push Not at hle
      have hgt : 2 * signRstar row N < ‖Y‖ := hle
      have h1 : 2 ≤ ‖Y‖ / signRstar row N := by
        rw [le_div_iff₀ hR]; linarith
      have h2 : 2 ≤ ‖Y‖ / signA row N := by
        rw [le_div_iff₀ ha]
        have : 2 * signA row N ≤ 2 * signRstar row N := by gcongr
        linarith
      have hchi1 : χ (‖Y‖ / signRstar row N) = 0 := hχ.eq_zero _ h1
      have hchi2 : χ (‖Y‖ / signA row N) = 0 := hχ.eq_zero _ h2
      have hzero : χ (‖Y‖ / signRstar row N) - χ (‖Y‖ / signA row N) = 0 := by
        rw [hchi1, hchi2, sub_self]
      rw [predictionForce, hzero, zero_smul, norm_zero]
      have htr : truncKernel row N 2 Y = 0 := by
        unfold truncKernel
        rw [if_neg (by linarith)]
        ring
      rw [htr, mul_zero]

/-! ## Derivative norm bound for the predicted force -/

lemma norm_fderiv_predictionForce_le_k3 {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    (h2R : 2 * signRstar row N ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ) (Y : Pos) :
    ‖fderiv ℝ (predictionForce α χ row N) Y‖ ≤
      ((3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)) *
        truncKernel row N 3 Y := by
  have hR : 0 < signRstar row N := lengthScale_pos (row.Rstar : ℝ) hN
  have ha : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hw : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
  have haR : signA row N ≤ signRstar row N := signA_le_signRstar' row hrow hN
  have hα0 : 0 < α := hα.pos
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hdα : α ≤ 2 - (row.d : ℝ) := by linarith
  have hd1 : (row.d : ℝ) ≤ 1 := by linarith [hα.one_lt]
  let CC : ℝ := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [hα0, hCχ0]
  let W0 : Pos := (3 * signW row N) • sureBasis 0
  have hfun : predictionForce α χ row N =
      fun Y' : Pos => RieszChaos.N2.rawKernelFun α χ (signRstar row N)
        (signA row N) (signW row N) (Y', W0) := by
    funext Y'
    exact congrFun (predictionForce_eq_rawKernelFun (α := α) hχ hrow hN) Y'
  rw [hfun]
  have hφ : ∀ Y' : Pos, ‖Y' - Y‖ ≤ 1 * ‖Y' - Y‖ ∧ ‖W0 - W0‖ ≤ 0 * ‖Y' - Y‖ := by
    intro Y'; simp
  have hcond := RieszChaos.N2.fderiv_slice_rawKernel_le
    (H := Pos) (α := α) (B := signRstar row N) (c := signA row N)
    (ν := signW row N) (d := (row.d : ℝ)) (A := 1) (Bv := 0)
    (χ := χ) hχ hR ha hw haR hα0 hd0 hdα h2R hCχ0 hCχ
    (hA0 := by norm_num) (hBv0 := by norm_num)
    (v₀ := Y) (φ := fun Y' : Pos => (Y', W0)) (Y := Y) (W := W0) hφ
  simp only [mul_one, mul_zero, zero_mul, add_zero] at hcond
  by_cases hout : ‖Y‖ < signA row N / 2 ∨ 2 * signRstar row N < ‖Y‖
  · rw [if_pos hout] at hcond
    rcases hout with hlt | hgt
    · have htrnn : 0 ≤ truncKernel row N 3 Y := by
        unfold truncKernel
        split_ifs <;> positivity
      exact hcond.trans (mul_nonneg hCC0 htrnn)
    · have htr0 : truncKernel row N 3 Y = 0 := by
        unfold truncKernel
        rw [if_neg (by linarith)]
        ring
      rw [htr0, mul_zero]
      exact hcond
  · rw [if_neg hout] at hcond
    push_neg at hout
    obtain ⟨hge, hle⟩ := hout
    have hr0 : 0 ≤ ‖Y‖ := norm_nonneg Y
    have hrpos : 0 < ‖Y‖ := by linarith [ha]
    have htr : truncKernel row N 3 Y =
        (signA row N + ‖Y‖) ^ (-(3 - (row.d : ℝ))) := by
      unfold truncKernel
      rw [if_pos hle]
      ring_nf
    have hcmp : ‖Y‖ ^ (-(3 - (row.d : ℝ))) ≤
        (3 : ℝ) ^ (3 - (row.d : ℝ)) *
          (signA row N + ‖Y‖) ^ (-(3 - (row.d : ℝ))) := by
      have hratio : signA row N + ‖Y‖ ≤ 3 * ‖Y‖ := by
        have : signA row N ≤ 2 * ‖Y‖ := by linarith
        linarith
      have hbpos : 0 < signA row N + ‖Y‖ := by positivity
      have hpow : (3 * ‖Y‖) ^ (-(3 - (row.d : ℝ))) ≤
          (signA row N + ‖Y‖) ^ (-(3 - (row.d : ℝ))) := by
        refine Real.rpow_le_rpow_of_nonpos hbpos hratio ?_
        linarith
      have h3pos : 0 < (3 : ℝ) ^ (-(3 - (row.d : ℝ))) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have h3 : (3 * ‖Y‖) ^ (-(3 - (row.d : ℝ))) =
          (3 : ℝ) ^ (-(3 - (row.d : ℝ))) * ‖Y‖ ^ (-(3 - (row.d : ℝ))) :=
        Real.mul_rpow (by norm_num) hr0
      have h3inv : ((3 : ℝ) ^ (-(3 - (row.d : ℝ))))⁻¹ =
          (3 : ℝ) ^ (3 - (row.d : ℝ)) := by
        rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1; ring
      calc ‖Y‖ ^ (-(3 - (row.d : ℝ)))
          = ((3 : ℝ) ^ (-(3 - (row.d : ℝ))))⁻¹ *
              ((3 : ℝ) ^ (-(3 - (row.d : ℝ))) *
                ‖Y‖ ^ (-(3 - (row.d : ℝ)))) := by
              rw [← mul_assoc, inv_mul_cancel₀ h3pos.ne', one_mul]
        _ ≤ ((3 : ℝ) ^ (-(3 - (row.d : ℝ))))⁻¹ *
              (signA row N + ‖Y‖) ^ (-(3 - (row.d : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h3pos.le)
              rw [← h3]
              exact hpow
        _ = (3 : ℝ) ^ (3 - (row.d : ℝ)) *
              (signA row N + ‖Y‖) ^ (-(3 - (row.d : ℝ))) := by rw [h3inv]
    have hCcoef0 : 0 ≤ 4 * (2 + α) + 6 * Cχ := by linarith [hα0, hCχ0]
    calc ‖fderiv ℝ (fun Y' : Pos => RieszChaos.N2.rawKernelFun α χ
            (signRstar row N) (signA row N) (signW row N) (Y', W0)) Y‖
        ≤ (4 * (2 + α) + 6 * Cχ) * ‖Y‖ ^ (-(3 - (row.d : ℝ))) := by
          simpa using hcond
      _ ≤ (4 * (2 + α) + 6 * Cχ) *
            ((3 : ℝ) ^ (3 - (row.d : ℝ)) *
              (signA row N + ‖Y‖) ^ (-(3 - (row.d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hcmp hCcoef0
      _ = ((3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)) *
            truncKernel row N 3 Y := by
          rw [htr]
          ring


/-! ## Eventual scale conditions -/


end RieszChaos.ProofsB.S11
