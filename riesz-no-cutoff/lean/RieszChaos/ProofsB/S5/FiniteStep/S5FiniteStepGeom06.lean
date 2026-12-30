module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom05

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
/-- Norm relation between the second derivative and the derivative of the
derivative map. -/
lemma norm_fderiv_fderiv_eq_iteratedFDeriv_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) (hf : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x) :
    ‖fderiv ℝ (fun y => fderiv ℝ f y) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  let e : (E →L[ℝ] F) ≃ₗᵢ[ℝ] (E [×1]→L[ℝ] F) :=
    (continuousMultilinearCurryFin1 ℝ E F).symm
  let ec : (E →L[ℝ] F) →L[ℝ] (E [×1]→L[ℝ] F) := e.toLinearIsometry.toContinuousLinearMap
  have hcoe : (ec : (E →L[ℝ] F) → (E [×1]→L[ℝ] F)) = (e : (E →L[ℝ] F) → (E [×1]→L[ℝ] F)) := rfl
  have hfun : iteratedFDeriv ℝ 1 f = ec ∘ (fderiv ℝ f) := by
    funext y
    ext m
    simp [hcoe, e, iteratedFDeriv_one_apply]
  rw [← norm_fderiv_iteratedFDeriv (n := 1) (f := f) (x := x)]
  rw [hfun, fderiv_comp x ec.differentiableAt hf]
  rw [ContinuousLinearMap.fderiv]
  have hcomp := ContinuousLinearMap.opNorm_linearIsometryEquiv_comp
    (𝕜₁ := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) e (fderiv ℝ (fun y => fderiv ℝ f y) x)
  exact hcomp.symm

/-- Global bound of the second derivative of `scaledPredictionQ`. -/
lemma norm_fderiv_fderiv_scaledPredictionQ_global_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (hχ : SmoothCutoff χ) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ2 : PredictionScaledForceDerivInput α χ row N lval 2) (p : Phase) :
    ‖fderiv ℝ (fun q : Phase =>
        fderiv ℝ (fun x : Phase =>
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x) q) p‖ ≤
      hQ2.C 2 * (signBPrime row N / lval) * signH row N * predMbar row N lval := by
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
  have hM := predictionMScaled_le_Mbar row hd hN hl hlh
    (signBPrime row N) (signH row N) p
  have hM' : predictionMScaled row N lval (signBPrime row N) (signH row N) p ≤
      predMbar row N lval := by simpa [predMbar] using hM
  have hC := hQ2.C_nonneg 2
  have hh : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hnonneg : 0 ≤ hQ2.C 2 * (signBPrime row N / lval) * signH row N := by
    have hb := signBPrime_pos' row hN
    positivity
  calc ‖fderiv ℝ (fun q : Phase =>
          fderiv ℝ (fun x : Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x) q) p‖
      = ‖iteratedFDeriv ℝ 2 F p‖ := heq
    _ ≤ hQ2.C 2 * (signBPrime row N / lval) * signH row N *
          predictionMScaled row N lval (signBPrime row N) (signH row N) p := h2
    _ ≤ hQ2.C 2 * (signBPrime row N / lval) * signH row N * predMbar row N lval := by
        gcongr

/-- Global Lipschitz bound for the derivative map of `scaledPredictionQ`. -/
lemma norm_fderiv_scaledPredictionQ_sub_le_global
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (hχ : SmoothCutoff χ) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ2 : PredictionScaledForceDerivInput α χ row N lval 2) (p q : Phase) :
    ‖fderiv ℝ (fun x : Phase =>
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x) p -
        fderiv ℝ (fun x : Phase =>
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x) q‖ ≤
      (hQ2.C 2 * (signBPrime row N / lval) * signH row N * predMbar row N lval) *
        ‖p - q‖ := by
  let F : Phase → Pos := fun x =>
    scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) x
  let G : Phase → (Phase →L[ℝ] Pos) := fun x => fderiv ℝ F x
  have hFcd : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_scaledPredictionQ hχ row hN hl (signBPrime row N) (signH row N)
  have hfd_cd : ContDiff ℝ (1 : ℕ∞) (fderiv ℝ F) :=
    hFcd.fderiv_right (m := 1) (by simp)
  have hGdiff : ∀ x : Phase, DifferentiableAt ℝ G x :=
    fun x => hfd_cd.differentiable (by norm_num) x
  have hbound : ∀ x : Phase,
      ‖fderiv ℝ G x‖ ≤
        hQ2.C 2 * (signBPrime row N / lval) * signH row N * predMbar row N lval :=
    fun x => norm_fderiv_fderiv_scaledPredictionQ_global_le hχ hd hN hl hlh hQ2 x
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := G) (C := hQ2.C 2 * (signBPrime row N / lval) * signH row N * predMbar row N lval)
    (s := Set.univ) (fun x _ => hGdiff x) (fun x _ => hbound x)
    convex_univ (mem_univ p) (mem_univ q)
  simpa [G, norm_sub_rev] using hmain


end RieszChaos
