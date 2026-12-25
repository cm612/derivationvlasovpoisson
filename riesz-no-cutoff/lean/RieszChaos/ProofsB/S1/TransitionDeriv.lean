module

public import RieszChaos.ProofsB.S1.DerivativeBounds

/-!
# Directional derivative of the explicit `Q_l` formula in the transition region
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

lemma hasDerivAt_line_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa using h
  have h2 := h1.const_add x
  simpa [add_comm] using h2

lemma hasDerivAt_norm_line_pos {Y v : Pos} (hY : Y ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖Y + t • v‖) ((‖Y‖)⁻¹ * ⟪Y, v⟫_ℝ) 0 := by
  have hdiff : DifferentiableAt ℝ (fun Y : Pos => ‖Y‖) Y :=
    (hasFDerivAt_norm_pos hY).differentiableAt
  have h := hasDerivAt_line_comp hdiff v
  have hf : fderiv ℝ (fun Y : Pos => ‖Y‖) Y = (‖Y‖)⁻¹ • innerSL ℝ Y :=
    (hasFDerivAt_norm_pos hY).fderiv
  rw [hf] at h
  simpa [innerSL_apply_apply, smul_eq_mul] using h

lemma hasDerivAt_predictionRadius_line (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W v : Pos) :
    HasDerivAt (fun t : ℝ => predictionRadius row N lval (W + t • v))
      (fderiv ℝ (predictionRadius row N lval) W v) 0 :=
  hasDerivAt_line_comp (hasFDerivAt_predictionRadius row hN hl W).differentiableAt v

/-- Explicit directional derivative of the `Q_l` formula. -/
noncomputable def predictionQLineDeriv (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (Y W v₁ v₂ : Pos) : Pos :=
  let n : ℝ := ‖Y‖
  let B : ℝ := predictionRadius row N lval W
  let ℓ : Pos := predictionGradRadius row N lval W
  let n' : ℝ := n⁻¹ * ⟪Y, v₁⟫_ℝ
  let b' : ℝ := fderiv ℝ (predictionRadius row N lval) W v₂
  let r : ℝ := n / B
  let r' : ℝ := (n' * B - n * b') / B ^ 2
  let u : Pos := rieszKernel α Y
  let u' : Pos := fderiv ℝ (rieszKernel α) Y v₁
  let ℓ' : Pos := fderiv ℝ (predictionGradRadius row N lval) W v₂
  let f' : ℝ := deriv (smoothExtend χ) r
  let f'' : ℝ := deriv (deriv (smoothExtend χ)) r
  let a' : ℝ := -f' * r'
  let c' : ℝ := (1 / 2 : ℝ) * (f'' * r' * n / B ^ 2 + f' * n' / B ^ 2 -
    2 * f' * n * b' / B ^ 3)
  a' • u + (1 - smoothExtend χ r) • u' + c' • crossPos ℓ (crossPos u W) +
    ((1 / 2 : ℝ) * f' * n / B ^ 2) •
      (crossPos ℓ' (crossPos u W) + crossPos ℓ (crossPos u' W + crossPos u v₂))

lemma hasDerivAt_predictionQ_line {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W v₁ v₂ : Pos) (hY : Y ≠ 0) :
    HasDerivAt (fun t : ℝ => predictionQ α χ row N lval (Y + t • v₁) (W + t • v₂))
      (predictionQLineDeriv α χ row N lval Y W v₁ v₂) 0 := by
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  -- line values and their first-order data
  have hNline : HasDerivAt (fun t : ℝ => ‖Y + t • v₁‖)
      ((‖Y‖)⁻¹ * ⟪Y, v₁⟫_ℝ) 0 := hasDerivAt_norm_line_pos hY
  have hBline : HasDerivAt (fun t : ℝ => predictionRadius row N lval (W + t • v₂))
      (fderiv ℝ (predictionRadius row N lval) W v₂) 0 :=
    hasDerivAt_predictionRadius_line row hN hl W v₂
  have hRline : HasDerivAt (fun t : ℝ => ‖Y + t • v₁‖ /
      predictionRadius row N lval (W + t • v₂))
      ((((‖Y‖)⁻¹ * ⟪Y, v₁⟫_ℝ) * predictionRadius row N lval W -
        ‖Y‖ * fderiv ℝ (predictionRadius row N lval) W v₂) /
        predictionRadius row N lval W ^ 2) 0 := by
    have hB0 : (fun t : ℝ => predictionRadius row N lval (W + t • v₂)) 0 =
        predictionRadius row N lval W := by simp
    have hden_ne : (fun t : ℝ => predictionRadius row N lval (W + t • v₂)) 0 ≠ 0 := by
      rw [hB0]; exact hBpos.ne'
    have hdiv := hNline.div hBline hden_ne
    convert hdiv using 1
    simp only [zero_smul, add_zero]
  have hr0 : (fun t : ℝ => ‖Y + t • v₁‖ / predictionRadius row N lval (W + t • v₂)) 0 =
      ‖Y‖ / predictionRadius row N lval W := by simp
  let r : ℝ := ‖Y‖ / predictionRadius row N lval W
  let n' : ℝ := (‖Y‖)⁻¹ * ⟪Y, v₁⟫_ℝ
  let b' : ℝ := fderiv ℝ (predictionRadius row N lval) W v₂
  let B : ℝ := predictionRadius row N lval W
  let n : ℝ := ‖Y‖
  let r' : ℝ := (n' * B - n * b') / B ^ 2
  have hRline' : HasDerivAt (fun t : ℝ => ‖Y + t • v₁‖ /
      predictionRadius row N lval (W + t • v₂)) r' 0 := by
    simpa [r', n', b', B, n] using hRline
  have hsmline : HasDerivAt (fun t : ℝ => smoothExtend χ (‖Y + t • v₁‖ /
      predictionRadius row N lval (W + t • v₂)))
      (deriv (smoothExtend χ) r * r') 0 := by
    have hsm_at : HasDerivAt (smoothExtend χ)
        (deriv (smoothExtend χ) (‖Y + (0 : ℝ) • v₁‖ / predictionRadius row N lval (W + (0 : ℝ) • v₂)))
        (‖Y + (0 : ℝ) • v₁‖ / predictionRadius row N lval (W + (0 : ℝ) • v₂)) := by
      simpa [r] using (differentiableAt_smoothExtend hχ r).hasDerivAt
    have hcomp := hsm_at.comp 0 hRline'
    convert hcomp using 1
    · funext t; rfl
    · simp [r]
  have hAline : HasDerivAt (fun t : ℝ => 1 - smoothExtend χ (‖Y + t • v₁‖ /
      predictionRadius row N lval (W + t • v₂)))
      (-(deriv (smoothExtend χ) r) * r') 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsmline
    convert h using 1
    ring
  have hfp_at : DifferentiableAt ℝ (deriv (smoothExtend χ)) r :=
    differentiableAt_deriv_smoothExtend hχ r
  have hfline : HasDerivAt (fun t : ℝ => deriv (smoothExtend χ) (‖Y + t • v₁‖ /
      predictionRadius row N lval (W + t • v₂)))
      (deriv (deriv (smoothExtend χ)) r * r') 0 := by
    have hfp_comp : HasDerivAt (deriv (smoothExtend χ))
        (deriv (deriv (smoothExtend χ)) (‖Y + (0 : ℝ) • v₁‖ / predictionRadius row N lval (W + (0 : ℝ) • v₂)))
        (‖Y + (0 : ℝ) • v₁‖ / predictionRadius row N lval (W + (0 : ℝ) • v₂)) := by
      simpa [r] using hfp_at.hasDerivAt
    have hcomp := hfp_comp.comp 0 hRline'
    convert hcomp using 1
    · funext t; rfl
    · simp [r]
  -- kernel and gradient line derivatives
  have hKdiff : DifferentiableAt ℝ (rieszKernel α) Y :=
    (contDiffAt_rieszKernel α hY).differentiableAt (by simp)
  have hKline : HasDerivAt (fun t : ℝ => rieszKernel α (Y + t • v₁))
      (fderiv ℝ (rieszKernel α) Y v₁) 0 := hasDerivAt_line_comp hKdiff v₁
  have hGdiff : DifferentiableAt ℝ (predictionGradRadius row N lval) W :=
    differentiableAt_predictionGradRadius row hN hl W
  have hGline : HasDerivAt (fun t : ℝ => predictionGradRadius row N lval (W + t • v₂))
      (fderiv ℝ (predictionGradRadius row N lval) W v₂) 0 :=
    hasDerivAt_line_comp hGdiff v₂
  have hWline : HasDerivAt (fun t : ℝ => W + t • v₂) v₂ 0 := hasDerivAt_line_fixed W v₂
  have hcrossline : HasDerivAt
      (fun t : ℝ => crossPos (rieszKernel α (Y + t • v₁)) (W + t • v₂))
      (crossPos (fderiv ℝ (rieszKernel α) Y v₁) W + crossPos (rieszKernel α Y) v₂) 0 := by
    have h := hasDerivAt_crossPos hKline hWline
    simpa [zero_smul, add_zero] using h
  have hc0line : HasDerivAt
      (fun t : ℝ => crossPos (rieszKernel α (Y + t • v₁)) (W + t • v₂))
      (crossPos (fderiv ℝ (rieszKernel α) Y v₁) W +
        crossPos (rieszKernel α Y) v₂) 0 := hcrossline
  have hcross2line : HasDerivAt
      (fun t : ℝ => crossPos (predictionGradRadius row N lval (W + t • v₂))
        (crossPos (rieszKernel α (Y + t • v₁)) (W + t • v₂)))
      (crossPos (fderiv ℝ (predictionGradRadius row N lval) W v₂)
          (crossPos (rieszKernel α Y) W) +
        crossPos (predictionGradRadius row N lval W)
          (crossPos (fderiv ℝ (rieszKernel α) Y v₁) W +
            crossPos (rieszKernel α Y) v₂)) 0 := by
    have h := hasDerivAt_crossPos hGline hc0line
    simpa [zero_smul, add_zero] using h
  -- coefficient `c_t = (1/2) f'(r_t) n_t / B_t^2`
  have hCline : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * (deriv (smoothExtend χ) (‖Y + t • v₁‖ /
        predictionRadius row N lval (W + t • v₂)) * ‖Y + t • v₁‖ /
        predictionRadius row N lval (W + t • v₂) ^ 2))
      ((1 / 2 : ℝ) * (deriv (deriv (smoothExtend χ)) r * r' * n / B ^ 2 +
        deriv (smoothExtend χ) r * n' / B ^ 2 -
        2 * deriv (smoothExtend χ) r * n * b' / B ^ 3)) 0 := by
    have hpow : HasDerivAt (fun t : ℝ => predictionRadius row N lval (W + t • v₂) ^ 2)
        (2 * predictionRadius row N lval W * fderiv ℝ (predictionRadius row N lval) W v₂) 0 := by
      have h := hBline.pow 2
      have hfun : ((fun t : ℝ => predictionRadius row N lval (W + t • v₂)) ^ 2) =
          fun t : ℝ => predictionRadius row N lval (W + t • v₂) ^ 2 := by
        funext t; rfl
      rw [hfun] at h
      simpa [B, b', zero_smul, add_zero] using h
    have hquot : HasDerivAt
        (fun t : ℝ => (deriv (smoothExtend χ) (‖Y + t • v₁‖ /
          predictionRadius row N lval (W + t • v₂)) * ‖Y + t • v₁‖) /
          predictionRadius row N lval (W + t • v₂) ^ 2)
        (((deriv (deriv (smoothExtend χ)) r * r') * n +
          deriv (smoothExtend χ) r * n') / B ^ 2 -
          (deriv (smoothExtend χ) r * n) *
            (2 * B * b') / (B ^ 2) ^ 2) 0 := by
      have hnumline : HasDerivAt
          (fun t : ℝ => deriv (smoothExtend χ) (‖Y + t • v₁‖ /
            predictionRadius row N lval (W + t • v₂)) * ‖Y + t • v₁‖)
          ((deriv (deriv (smoothExtend χ)) r * r') * n +
            deriv (smoothExtend χ) r * n') 0 := by
        have h := hfline.mul hNline
        convert h using 1
        simp only [zero_smul, add_zero, n, r]
        ring
      have hden_ne2 : (fun t : ℝ => predictionRadius row N lval (W + t • v₂) ^ 2) 0 ≠ 0 := by
        simp only [zero_smul, add_zero]
        exact (pow_pos hBpos 2).ne'
      have hdiv := hnumline.div hpow hden_ne2
      convert hdiv using 1
      simp only [zero_smul, add_zero, B, b', n]
      field_simp [hBpos.ne']
      ring
    have hconst := hquot.const_mul (1 / 2 : ℝ)
    convert hconst using 1
    field_simp [hBpos.ne']
  -- assemble
  have hprod1 := hAline.smul hKline
  have hprod2 := hCline.smul hcross2line
  have hsum := hprod1.add hprod2
  simp only [zero_smul, add_zero] at hsum
  have hfun : (fun t : ℝ => predictionQ α χ row N lval (Y + t • v₁) (W + t • v₂)) =
      fun t : ℝ =>
        (1 - smoothExtend χ (‖Y + t • v₁‖ / predictionRadius row N lval (W + t • v₂))) •
          rieszKernel α (Y + t • v₁) +
        ((1 / 2 : ℝ) * (deriv (smoothExtend χ) (‖Y + t • v₁‖ /
          predictionRadius row N lval (W + t • v₂)) * ‖Y + t • v₁‖ /
          predictionRadius row N lval (W + t • v₂) ^ 2)) •
          crossPos (predictionGradRadius row N lval (W + t • v₂))
            (crossPos (rieszKernel α (Y + t • v₁)) (W + t • v₂)) := by
    funext t
    exact predictionQ_eq_explicit hχ row hN hl (Y + t • v₁) (W + t • v₂)
  rw [hfun]
  convert hsum using 1
  · -- derivative equality
    simp only [predictionQLineDeriv, r, n', b', B, n, r']
    ring_nf
    -- vector module expression; need distribute scalar addition
    module

end RieszChaos
