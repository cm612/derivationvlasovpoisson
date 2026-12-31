module

public import RieszChaos.ProofsB.S5.S5Majorant
public import RieszChaos.ProofsB.S5.Base.S5PersistenceCore
public import RieszChaos.ProofsB.S5.S5OneStepCore

/-! # Force errors under a uniformly small scaled displacement -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff

namespace RieszChaos.ProofsB

private theorem sge_norm_fderivQ_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1) (p : Phase) :
    ‖fderiv ℝ (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) p‖ ≤
      hQ.C 1 * signH row N *
        predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
  have h1 := hQ.deriv 1 le_rfl le_rfl p
  rw [norm_iteratedFDeriv_one] at h1
  rw [pow_zero, mul_one] at h1
  exact h1

set_option maxHeartbeats 400000 in
/-- Local (mean-value) Lipschitz bound for `scaledPredictionQ`, with the
pointwise majorant bound taken on the segment. -/
private theorem sge_norm_Q_sub_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    {p q : Phase} {M : ℝ}
    (hM : ∀ x ∈ segment ℝ p q,
      predictionMScaled row N lval (signBPrime row N) (signH row N) x ≤ M) :
    ‖scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) p -
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q‖ ≤
      (hQ.C 1 * signH row N * M) * ‖p - q‖ := by
  let F : Phase → Pos := fun x =>
    scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_scaledPredictionQ hχ row hN hl (signBPrime row N) (signH row N)
  have hFdiff : ∀ x : Phase, DifferentiableAt ℝ F x :=
    fun x => hFcd.differentiable (by simp) x
  have hC : 0 ≤ hQ.C 1 * signH row N := by
    have hC0 := hQ.C_nonneg 1
    have hh : 0 < signH row N := signH_pos'' row hN
    positivity
  have hbound : ∀ x ∈ segment ℝ p q,
      ‖fderiv ℝ F x‖ ≤ hQ.C 1 * signH row N * M := by
    intro x hx
    have h1 := sge_norm_fderivQ_le hχ hN hl hQ x
    exact h1.trans (mul_le_mul_of_nonneg_left (hM x hx) hC)
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := F) (C := hQ.C 1 * signH row N * M) (s := segment ℝ p q)
    (fun x _ => hFdiff x) hbound (convex_segment p q)
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa [F, norm_sub_rev] using hmain

private theorem sge_MScaled_segment
    (row : ScalesRow) (hd : (row.d : ℝ) < 1) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {p q ref : Phase} {ε : ℝ}
    (hp : ‖p - ref‖ ≤ ε) (hq : ‖q - ref‖ ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 2)
    {x : Phase} (hx : x ∈ segment ℝ p q) :
    predictionMScaled row N lval (signBPrime row N) (signH row N) x ≤
      9 * predictionMScaled row N lval (signBPrime row N) (signH row N) ref := by
  have hxclose : ‖x - ref‖ ≤ ε := by
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ht, rfl⟩
    have hlin : (1 - t) • p + t • q - ref =
        (1 - t) • (p - ref) + t • (q - ref) := by
      rw [smul_sub, smul_sub]
      simp only [sub_smul, one_smul]
      abel
    rw [hlin]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    calc ‖(1 - t) • (p - ref) + t • (q - ref)‖
        ≤ ‖(1 - t) • (p - ref)‖ + ‖t • (q - ref)‖ := norm_add_le _ _
      _ = (1 - t) * ‖p - ref‖ + t * ‖q - ref‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * ε + t * ε := by
          exact add_le_add (mul_le_mul_of_nonneg_left hp (by linarith))
            (mul_le_mul_of_nonneg_left hq ht0)
      _ = ε := by ring
  exact predictionMScaled_le_of_close row hd hrow hN hl hlh hxclose hε


theorem sge_pair_force_move {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l) (hlh : l ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N l 1)
    (p q : Phase) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ l / 2)
    (hc : ‖scalePhase (signBPrime row N) (signH row N) p -
      scalePhase (signBPrime row N) (signH row N) q‖ ≤ ε) :
    ‖predictionQ α χ row N l p.1 p.2 - predictionQ α χ row N l q.1 q.2‖ ≤
      (9 * hQ.C 1 * ε) * signBPrime row N * predictionM row N l q.1 q.2 := by
  let b := signBPrime row N
  let h := signH row N
  have hb : 0 < b := signBPrime_pos' row hN
  have hh : 0 < h := signH_pos' row hN
  have hM (x : Phase) (hx : x ∈ segment ℝ (scalePhase b h p) (scalePhase b h q)) :
      predictionMScaled row N l b h x ≤ 9 * predictionM row N l q.1 q.2 := by
    rw [← predictionMScaled_scalePhase row N l b h hb.ne' hh.ne' q]
    exact sge_MScaled_segment row hd hrow hN hl hlh hc
      (by simpa only [b, h, sub_self, norm_zero] using hε0) hε hx
  have hv := sge_norm_Q_sub_le hχ hN hl hQ hM
  rw [scaledPredictionQ_scalePhase hb.ne' hh.ne', scaledPredictionQ_scalePhase hb.ne' hh.ne',
    ← smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hh.le hb.le)] at hv
  have hm : 0 ≤ predictionM row N l q.1 q.2 :=
    zero_le_one.trans (predictionM_ge_one row hN hl _ _)
  have hbound := hv.trans (mul_le_mul_of_nonneg_left hc (by
    have := hQ.C_nonneg 1
    positivity))
  apply (mul_le_mul_iff_of_pos_left (div_pos hh hb)).mp
  refine hbound.trans_eq ?_

  field_simp [hb.ne'] <;> ring

#print axioms sge_norm_fderivQ_le
#print axioms sge_norm_Q_sub_le
#print axioms sge_MScaled_segment
#print axioms sge_pair_force_move

end RieszChaos.ProofsB
