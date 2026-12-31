module
public import RieszChaos.ProofsB.SignCore.SgePathOuter
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom03

@[expose] public section
open Finset
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Crude global mark-derivative bounds for differentiating the time integral
of a force. These constants may depend on the particle count. -/
theorem sge_path_outer_regular {α : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l) (hlh : l ≤ signH row N) {J : ℕ}
    (F : PredictionScaledForceDerivInput α χ row N l J) :
    let G := sgePathOuter α χ row N l (signBPrime row N) (signH row N)
    ContDiff ℝ (J : ℕ∞) G ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ j ≤ J, ∀ z, ‖iteratedFDeriv ℝ j G z‖ ≤ K := by
  let b := signBPrime row N
  let h := signH row N
  let G := sgePathOuter α χ row N l b h
  let g := scaledPredictionQ α χ row N l b h
  have hb := signBPrime_pos' row hN
  have hh := signH_pos' row hN
  have hc : ContDiff ℝ (J : ℕ∞) g := (contDiff_scaledPredictionQ hχ row hN hl b h).of_le (by simp)
  have hG : ContDiff ℝ (J : ℕ∞) G :=
    (hc.comp (contDiff_fst.sub contDiff_snd)).const_smul _
  have hM (z : Phase) : predictionMScaled row N l b h z ≤ 1 + l^(-3 + (row.d : ℝ)) := by
    unfold predictionMScaled predictionM
    refine add_le_add le_rfl ?_
    refine Real.rpow_le_rpow_of_nonpos hl ?_ (by linarith)
    exact (predictionRadius_ge_lval row hd hN hl hlh ((b / h) • z.2)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hM0 : 0 ≤ 1 + l^(-3 + (row.d : ℝ)) := by positivity
  let K₀ := (b / h / (N : ℝ)) * ((h / b) * predictionQUnscaledBound hα hχ row hd hN hl hlh)
  let K (j : ℕ) := (b / h / (N : ℝ)) *
    (F.C j * (b/l)^(j-1) * h * (1+l^(-3+(row.d : ℝ)))) * 2^j
  have hc0 := predictionQUnscaledBound_nonneg hα hχ row hd hN hl hlh
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK (j : ℕ) : 0 ≤ K j := by
    have hC := F.C_nonneg j
    dsimp [K]
    positivity
  refine ⟨hG, K₀ + ∑ j ∈ range (J+1), K j, add_nonneg hK₀ (sum_nonneg fun j _ => hK j), ?_⟩
  intro j hj z
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero]
    unfold sgePathOuter scaledPredictionQ
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h0 := norm_predictionQ_le_unscaledBound hα hχ row hd hN hl hlh
      (b • (z.1-z.2).1) ((b/h) • (z.1-z.2).2)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h0 (by positivity))
      (by positivity)).trans ?_
    exact le_add_of_nonneg_right (sum_nonneg fun k _ => hK k)
  · have hs := sge_path_outer_deriv hb hh (hc.of_le (by exact_mod_cast hj)) z
    have hQ : ‖iteratedFDeriv ℝ (j+1) g (z.1-z.2)‖ ≤
        F.C (j+1) * (b/l)^((j+1)-1) * h * (1+l^(-3+(row.d : ℝ))) := by
      have hC := F.C_nonneg (j+1)
      exact (F.deriv (j+1) (by omega) hj (z.1-z.2)).trans
        (mul_le_mul_of_nonneg_left (hM _) (by positivity))
    refine hs.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity)).trans ?_)
    exact (single_le_sum (fun k _ => hK k) (mem_range.mpr (by omega)) :
        K (j+1) ≤ ∑ k ∈ range (J+1), K k).trans (le_add_of_nonneg_left hK₀)

#print axioms sge_path_outer_regular

end RieszChaos.ProofsB
