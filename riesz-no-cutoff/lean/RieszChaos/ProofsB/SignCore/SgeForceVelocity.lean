module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase07
public import RieszChaos.ProofsB.SignCore.SgeForceTheta
public import RieszChaos.ProofsB.SignCore.SgeForceNorm

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_predictionQGamma_iteratedFDeriv_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ W : Pos,
      ‖iteratedFDeriv ℝ m (predictionQGamma row N lval) W‖ ≤
        C * ((1 + ‖W‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2 + 1))) := by
  choose Cg hCg0 hCg using sge_iteratedDeriv_gammaS_bound
  intro m
  let Csum : ℝ := ∑ j ∈ Finset.range (m + 1), Cg j
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg (fun j _ => hCg0 j)
  have hCsum_ge : ∀ j ≤ m, Cg j ≤ Csum := by
    intro j hj
    have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    exact Finset.single_le_sum (fun l _ => hCg0 l) hmem
  obtain ⟨C0, hC00, hC0⟩ := sge_norm_iteratedFDeriv_comp_norm_sq_rpow m
  refine ⟨C0 * Csum, mul_nonneg hC00 hCsum0, ?_⟩
  intro N hN lval hl hlh W
  set θ2 : ℝ := predictionTheta row N lval ^ 2 with hθ2def
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ2pos : 0 < θ2 := by rw [hθ2def]; exact pow_pos hθpos 2
  have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
  have hθ2le : θ2 ≤ 1 := by
    rw [hθ2def]; nlinarith [sq_nonneg (predictionTheta row N lval)]
  have hbound : ∀ j : ℕ, j ≤ m →
      |iteratedDeriv j (fun s : ℝ => ((1 + s) * (θ2 + s))⁻¹) (‖W‖ ^ 2)| ≤
        Csum * (1 + ‖W‖ ^ 2)⁻¹ *
          (θ2 + ‖W‖ ^ 2) ^ (-((j : ℝ) + 1)) := by
    intro j hj
    have h1 := hCg j θ2 hθ2pos hθ2le (‖W‖ ^ 2) (sq_nonneg ‖W‖)
    have h1s : 0 < 1 + ‖W‖ ^ 2 := by positivity
    have h2s : 0 < θ2 + ‖W‖ ^ 2 := by linarith [sq_nonneg ‖W‖]
    have hfac1 : 0 ≤ (1 + ‖W‖ ^ 2)⁻¹ := by positivity
    have hfac2 : 0 ≤ (θ2 + ‖W‖ ^ 2) ^ (-((j : ℝ) + 1)) := Real.rpow_nonneg h2s.le _
    have hle := mul_le_mul_of_nonneg_right (hCsum_ge j hj) (mul_nonneg hfac1 hfac2)
    exact h1.trans (by simpa [mul_assoc] using hle)
  have h := hC0 (fun s : ℝ => ((1 + s) * (θ2 + s))⁻¹) θ2 hθ2pos (1 : ℝ)
    (fun s hs => contDiffAt_gammaS θ2 hs hθ2pos) W Csum hCsum0 hbound
  have hfun_eq : predictionQGamma row N lval =
      fun W : Pos => ((1 + ‖W‖ ^ 2) * (θ2 + ‖W‖ ^ 2))⁻¹ := by
    funext W
    simp [predictionQGamma, hθ2def]
  rw [hfun_eq]
  refine h.trans (le_of_eq ?_)
  simp [hθ2def]

lemma sge_predictionQAlpha_iteratedFDeriv_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ W : Pos,
      ‖iteratedFDeriv ℝ m (predictionQAlpha row N lval) W‖ ≤
        C * ((1 + ‖W‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) ^ (-((m : ℝ) / 2))) := by
  choose Cg hCg0 hCg using sge_iteratedDeriv_alphaS_bound
  intro m
  let Csum : ℝ := ∑ j ∈ Finset.range (m + 1), Cg j
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg (fun j _ => hCg0 j)
  have hCsum_ge : ∀ j ≤ m, Cg j ≤ Csum := by
    intro j hj
    have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    exact Finset.single_le_sum (fun l _ => hCg0 l) hmem
  obtain ⟨C0, hC00, hC0⟩ := sge_norm_iteratedFDeriv_comp_norm_sq_rpow m
  refine ⟨C0 * Csum, mul_nonneg hC00 hCsum0, ?_⟩
  intro N hN lval hl hlh W
  set θ2 : ℝ := predictionTheta row N lval ^ 2 with hθ2def
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ2pos : 0 < θ2 := by rw [hθ2def]; exact pow_pos hθpos 2
  have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
  have hθ2le : θ2 ≤ 1 := by
    rw [hθ2def]; nlinarith [sq_nonneg (predictionTheta row N lval)]
  have hbound : ∀ j : ℕ, j ≤ m →
      |iteratedDeriv j (fun s : ℝ => s * ((1 + s) * (θ2 + s))⁻¹) (‖W‖ ^ 2)| ≤
        Csum * (1 + ‖W‖ ^ 2)⁻¹ *
          (θ2 + ‖W‖ ^ 2) ^ (-((j : ℝ) + 0)) := by
    intro j hj
    have h1 := hCg j θ2 hθ2pos hθ2le (‖W‖ ^ 2) (sq_nonneg ‖W‖)
    have h1s : 0 < 1 + ‖W‖ ^ 2 := by positivity
    have h2s : 0 < θ2 + ‖W‖ ^ 2 := by linarith [sq_nonneg ‖W‖]
    have hfac1 : 0 ≤ (1 + ‖W‖ ^ 2)⁻¹ := by positivity
    have hfac2 : 0 ≤ (θ2 + ‖W‖ ^ 2) ^ (-((j : ℝ) + 0)) := Real.rpow_nonneg h2s.le _
    have hle := mul_le_mul_of_nonneg_right (hCsum_ge j hj) (mul_nonneg hfac1 hfac2)
    exact h1.trans (by simpa [mul_assoc] using hle)
  have h := hC0 (fun s : ℝ => s * ((1 + s) * (θ2 + s))⁻¹) θ2 hθ2pos (0 : ℝ)
    (fun s hs => contDiffAt_id.mul (contDiffAt_gammaS θ2 hs hθ2pos)) W Csum hCsum0 hbound
  have hfun_eq : predictionQAlpha row N lval =
      fun W : Pos => ‖W‖ ^ 2 * ((1 + ‖W‖ ^ 2) * (θ2 + ‖W‖ ^ 2))⁻¹ := by
    funext W
    simp [predictionQAlpha, predictionQGamma, hθ2def]
  rw [hfun_eq]
  refine h.trans (le_of_eq ?_)
  simp [hθ2def]

#print axioms sge_predictionQGamma_iteratedFDeriv_le
#print axioms sge_predictionQAlpha_iteratedFDeriv_le

end RieszChaos.ProofsB
