module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBounds03
public import RieszChaos.ProofsB.SignCore.SgeForceTransition
public import RieszChaos.ProofsB.SignCore.SgeForceExterior

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

theorem sge_force_uniform
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ p : Phase,
      ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval
            (signBPrime row N) (signH row N) q) p‖ ≤
        C * (signBPrime row N / lval) ^ (k - 1) * signH row N *
          predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
  obtain ⟨Ct, hCt0, hCt⟩ :=
    sge_norm_iteratedFDeriv_scaledPredictionQ_transition hα hχ row hrow hd k hk
  obtain ⟨Co, hCo0, hCo⟩ :=
    sge_norm_iteratedFDeriv_scaledPredictionQ_outer hα hχ row k hk
  let Cscale : ℝ := max 1 ((3 / 2 : ℝ) ^ (3 - (row.d : ℝ)))
  have hCscale0 : 0 ≤ Cscale := by positivity
  let Cmax : ℝ := max (Ct * 3 ^ (3 - (row.d : ℝ))) (Co * Cscale)
  have hCmax0 : 0 ≤ Cmax := by
    refine le_trans ?_ (le_max_left _ _)
    have h1 : 0 ≤ (3 : ℝ) ^ (3 - (row.d : ℝ)) := Real.rpow_nonneg (by norm_num) _
    exact mul_nonneg hCt0 h1
  refine ⟨Cmax, hCmax0, ?_⟩
  intro N hN lval hl hlh p
  set b : ℝ := signBPrime row N with hbdef
  set h : ℝ := signH row N with hhdef
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  set Y : Pos := b • p.1 with hYdef
  set W : Pos := (b / h) • p.2 with hWdef
  set B : ℝ := predictionRadius row N lval W with hBdef
  have hB0 : 0 < B := predictionRadius_pos row hN hl W
  have hM1 : 1 ≤ predictionM row N lval Y W := predictionM_ge_one row hN hl Y W
  have hMnn : 0 ≤ predictionM row N lval Y W := by linarith
  have htarget_nonneg : 0 ≤ (b / lval) ^ (k - 1) * h * predictionM row N lval Y W := by
    have h1 : 0 ≤ (b / lval) ^ (k - 1) :=
      pow_nonneg (div_nonneg hbpos.le hl.le) _
    exact mul_nonneg (mul_nonneg h1 hhpos.le) hMnn
  have hMtarget : predictionMScaled row N lval (signBPrime row N) (signH row N) p =
      predictionM row N lval Y W := by
    simp [predictionMScaled, b, h, Y, W, hYdef, hWdef]
  rw [hMtarget]
  by_cases hBY : B ≤ ‖Y‖
  · by_cases hY2B : ‖Y‖ ≤ 2 * B
    · -- transition region
      have ht : ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖ ≤
          Ct * h * b ^ (k - 1) * B ^ (-α - (k : ℝ)) := by
        have htmp := hCt hN hl hlh p
        dsimp only at htmp
        have hBY' : predictionRadius row N lval ((b / h) • p.2) ≤ ‖b • p.1‖ := by
          simpa [hBdef, hWdef, hYdef] using hBY
        have hY2B' : ‖b • p.1‖ ≤ 2 * predictionRadius row N lval ((b / h) • p.2) := by
          simpa [hBdef, hWdef, hYdef] using hY2B
        exact htmp hBY' hY2B'
      have hscale := predictionRadius_rpow_neg_le_M_transition
        row hrow hd hα hdα hN hl hlh hY2B k hk
      have ht' : ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖ ≤
          Ct * h * b ^ (k - 1) *
            (3 ^ (3 - (row.d : ℝ)) * predictionM row N lval Y W *
              lval ^ (-((k - 1 : ℕ) : ℝ))) := by
        refine ht.trans ?_
        have hbkn_nn : 0 ≤ b ^ (k - 1) := pow_nonneg hbpos.le _
        have hcoef : 0 ≤ Ct * h * b ^ (k - 1) :=
          mul_nonneg (mul_nonneg hCt0 hhpos.le) hbkn_nn
        exact mul_le_mul_of_nonneg_left hscale hcoef
      have hrewrite : Ct * h * b ^ (k - 1) *
            (3 ^ (3 - (row.d : ℝ)) * predictionM row N lval Y W *
              lval ^ (-((k - 1 : ℕ) : ℝ))) =
          (Ct * 3 ^ (3 - (row.d : ℝ))) *
            ((b / lval) ^ (k - 1) * h * predictionM row N lval Y W) := by
        rw [div_pow_eq_mul_rpow_neg b lval hl (k - 1)]
        ring
      have hle : (Ct * 3 ^ (3 - (row.d : ℝ))) * ((b / lval) ^ (k - 1) * h *
            predictionM row N lval Y W) ≤
          Cmax * ((b / lval) ^ (k - 1) * h * predictionM row N lval Y W) := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) htarget_nonneg
      calc ‖iteratedFDeriv ℝ k
            (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖
          ≤ Ct * h * b ^ (k - 1) *
              (3 ^ (3 - (row.d : ℝ)) * predictionM row N lval Y W *
                lval ^ (-((k - 1 : ℕ) : ℝ))) := ht'
        _ = (Ct * 3 ^ (3 - (row.d : ℝ))) *
              ((b / lval) ^ (k - 1) * h * predictionM row N lval Y W) := hrewrite
        _ ≤ Cmax * ((b / lval) ^ (k - 1) * h * predictionM row N lval Y W) := hle
        _ = Cmax * (b / lval) ^ (k - 1) * h * predictionM row N lval Y W := by ring
    · -- outer region
      have hYgt : 2 * B < ‖Y‖ := lt_of_not_ge hY2B
      have ho : ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖ ≤
          Co * h * b ^ (k - 1) * ‖Y‖ ^ (-α - (k : ℝ)) := by
        have htmp := hCo hN hl p
        dsimp only at htmp
        have hYgt' : 2 * predictionRadius row N lval ((b / h) • p.2) < ‖b • p.1‖ := by
          simpa [hBdef, hWdef, hYdef] using hYgt
        exact htmp hYgt'
      have hscale := rpow_neg_le_M_outer
        row hrow hd hα hdα hN hl hlh (le_of_lt hYgt) k hk
      have hscale' : ‖Y‖ ^ (-α - (k : ℝ)) ≤
          Cscale * predictionM row N lval Y W * lval ^ (-((k - 1 : ℕ) : ℝ)) := by
        simpa [Cscale] using hscale
      have ho' : ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖ ≤
          Co * h * b ^ (k - 1) *
            (Cscale * predictionM row N lval Y W * lval ^ (-((k - 1 : ℕ) : ℝ))) := by
        refine ho.trans ?_
        have hbkn_nn : 0 ≤ b ^ (k - 1) := pow_nonneg hbpos.le _
        have hcoef : 0 ≤ Co * h * b ^ (k - 1) :=
          mul_nonneg (mul_nonneg hCo0 hhpos.le) hbkn_nn
        exact mul_le_mul_of_nonneg_left hscale' hcoef
      have hrewrite : Co * h * b ^ (k - 1) *
            (Cscale * predictionM row N lval Y W * lval ^ (-((k - 1 : ℕ) : ℝ))) =
          (Co * Cscale) * ((b / lval) ^ (k - 1) * h * predictionM row N lval Y W) := by
        rw [div_pow_eq_mul_rpow_neg b lval hl (k - 1)]
        ring
      have hle : (Co * Cscale) * ((b / lval) ^ (k - 1) * h *
            predictionM row N lval Y W) ≤
          Cmax * ((b / lval) ^ (k - 1) * h * predictionM row N lval Y W) := by
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) htarget_nonneg
      calc ‖iteratedFDeriv ℝ k
            (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖
          ≤ Co * h * b ^ (k - 1) *
              (Cscale * predictionM row N lval Y W * lval ^ (-((k - 1 : ℕ) : ℝ))) := ho'
        _ = (Co * Cscale) * ((b / lval) ^ (k - 1) * h * predictionM row N lval Y W) := hrewrite
        _ ≤ Cmax * ((b / lval) ^ (k - 1) * h * predictionM row N lval Y W) := hle
        _ = Cmax * (b / lval) ^ (k - 1) * h * predictionM row N lval Y W := by ring
  · -- inner region
    have hlt : ‖b • p.1‖ < predictionRadius row N lval ((b / h) • p.2) := by
      have := lt_of_not_ge hBY
      simpa [hBdef, hWdef, hYdef] using this
    have hzero := iteratedFDeriv_scaledPredictionQ_eq_zero_of_lt (α := α) hχ row hN hl k p hlt
    rw [hzero]
    have hnonneg : 0 ≤ Cmax * (b / lval) ^ (k - 1) * h * predictionM row N lval Y W := by
      have h1 : 0 ≤ (b / lval) ^ (k - 1) := pow_nonneg (div_nonneg hbpos.le hl.le) _
      exact mul_nonneg (mul_nonneg (mul_nonneg hCmax0 h1) hhpos.le) hMnn
    simpa using hnonneg

#print axioms sge_force_uniform

end RieszChaos.ProofsB
