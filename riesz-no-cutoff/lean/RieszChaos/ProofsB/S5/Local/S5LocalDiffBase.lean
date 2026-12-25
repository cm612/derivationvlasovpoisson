module

public import RieszChaos.ProofsB.S5.Local.S5LocalGoodChain
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom06

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! ## Pointwise local forms of the force derivative bounds -/

/-- Pointwise first-derivative bound for `scaledPredictionQ` with the
unreplaced majorant `predictionMScaled`. -/
lemma norm_fderiv_scaledPredictionQ_le_majorant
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
lemma norm_scaledPredictionQ_sub_le_of_majorant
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
    have h1 := norm_fderiv_scaledPredictionQ_le_majorant hχ hN hl hQ x
    exact h1.trans (mul_le_mul_of_nonneg_left (hM x hx) hC)
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := F) (C := hQ.C 1 * signH row N * M) (s := segment ℝ p q)
    (fun x _ => hFdiff x) hbound (convex_segment p q)
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa [F, norm_sub_rev] using hmain

set_option maxHeartbeats 400000 in
/-- Pointwise second-derivative bound for `scaledPredictionQ` with the
unreplaced majorant. -/
lemma norm_fderiv_fderiv_scaledPredictionQ_le_majorant
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
    (hQ2 : PredictionScaledForceDerivInput α χ row N lval 2) (p : Phase) :
    ‖fderiv ℝ (fun q : Phase =>
        fderiv ℝ (fun x : Phase =>
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x) q) p‖ ≤
      hQ2.C 2 * (signBPrime row N / lval) * signH row N *
        predictionMScaled row N lval (signBPrime row N) (signH row N) p := by
  let F : Phase → Pos := fun x =>
    scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_scaledPredictionQ hχ row hN hl (signBPrime row N) (signH row N)
  have hfd_cd : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ F) :=
    hFcd.fderiv_right (m := 1) (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ F) p :=
    hfd_cd.differentiable (by norm_num) p
  have heq := norm_fderiv_fderiv_eq_iteratedFDeriv_two F p hfd_diff
  have h2 := hQ2.deriv 2 (by norm_num) le_rfl p
  have hpow : (signBPrime row N / lval) ^ (2 - 1 : ℕ) =
      signBPrime row N / lval := by norm_num
  rw [hpow] at h2
  calc ‖fderiv ℝ (fun q : Phase =>
          fderiv ℝ (fun x : Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x) q) p‖
      = ‖iteratedFDeriv ℝ 2 F p‖ := heq
    _ ≤ hQ2.C 2 * (signBPrime row N / lval) * signH row N *
          predictionMScaled row N lval (signBPrime row N) (signH row N) p := h2

set_option maxHeartbeats 400000 in
/-- Local (mean-value) Lipschitz bound for `fderiv (scaledPredictionQ)` on a
segment where the pointwise majorant is bounded by `M`. -/
lemma norm_fderiv_scaledPredictionQ_sub_le_of_majorant
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (hl : 0 < lval)
    (hQ2 : PredictionScaledForceDerivInput α χ row N lval 2)
    {p q : Phase} {M : ℝ}
    (hM : ∀ x ∈ segment ℝ p q,
      predictionMScaled row N lval (signBPrime row N) (signH row N) x ≤ M) :
    ‖fderiv ℝ (fun x : Phase =>
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x) p -
        fderiv ℝ (fun x : Phase =>
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x) q‖ ≤
      (hQ2.C 2 * (signBPrime row N / lval) * signH row N * M) * ‖p - q‖ := by
  let F : Phase → Pos := fun x =>
    scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x
  let G : Phase → (Phase →L[ℝ] Pos) := fun x => fderiv ℝ F x
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_scaledPredictionQ hχ row hN hl (signBPrime row N) (signH row N)
  have hfd_cd : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ F) :=
    hFcd.fderiv_right (m := 1) (by simp)
  have hGdiff : ∀ x : Phase, DifferentiableAt ℝ G x :=
    fun x => hfd_cd.differentiable (by norm_num) x
  have hC : 0 ≤ hQ2.C 2 * (signBPrime row N / lval) * signH row N := by
    have hC0 := hQ2.C_nonneg 2
    have hb : 0 < signBPrime row N := signBPrime_pos' row hN
    have hh : 0 < signH row N := signH_pos'' row hN
    positivity
  have hbound : ∀ x ∈ segment ℝ p q,
      ‖fderiv ℝ G x‖ ≤ hQ2.C 2 * (signBPrime row N / lval) * signH row N * M := by
    intro x hx
    have h1 := norm_fderiv_fderiv_scaledPredictionQ_le_majorant hχ hN hl hQ2 x
    exact h1.trans (mul_le_mul_of_nonneg_left (hM x hx) hC)
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := G) (C := hQ2.C 2 * (signBPrime row N / lval) * signH row N * M)
    (s := segment ℝ p q)
    (fun x _ => hGdiff x) hbound (convex_segment p q)
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa [G, F, norm_sub_rev] using hmain

/-- If both endpoints of a segment are within `ε` of a reference point and the
neighbourhood condition holds, the majorant is at most `9` times its value at
the reference point on the whole segment. -/
lemma predictionMScaled_le_of_close_segment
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

end RieszChaos
