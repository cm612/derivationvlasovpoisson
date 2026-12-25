module

public import RieszChaos.ProofsB.S1.CurlSupport
public import RieszChaos.ProofsB.S1.RadiusGrad
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Explicit formula for `Q_l` as a cutoff of `K` plus a rank-one curl term
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

lemma hasDerivAt_line_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const v
      simpa using h
    have h2 := h1.const_add x
    simpa [add_comm] using h2
  have hl : HasFDerivAt f (fderiv ℝ f x) ((fun t : ℝ => x + t • v) 0) := by
    simpa using hf.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hl hline

lemma inner_sureBasis_right (v : Pos) (j : Fin 3) :
    ⟪v, sureBasis j⟫_ℝ = v j := by
  simp [sureBasis, EuclideanSpace.inner_single_right]

lemma curlSecond_eq_of_fderiv_second_apply (F : Pos × Pos → Pos) (p : Pos × Pos)
    (a coef : ℝ) (ℓ c0 K : Pos)
    (h : ∀ v : Pos, fderiv ℝ F p ((0 : Pos), v) =
      (coef * ⟪ℓ, v⟫_ℝ) • c0 + a • crossPos K v) :
    curlSecond F p = (2 * a) • K + coef • crossPos ℓ c0 := by
  ext i
  fin_cases i
  all_goals simp [curlSecond, h, crossPos_apply, sureBasis, EuclideanSpace.inner_single_right]
  all_goals ring

/-- Explicit formula for `predictionQ`: cutoff part plus the curl of the
velocity-dependent radius term. -/
theorem predictionQ_eq_explicit {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W : Pos) :
    predictionQ α χ row N lval Y W =
      (1 - smoothExtend χ (‖Y‖ / predictionRadius row N lval W)) • rieszKernel α Y +
        ((1 / 2 : ℝ) * (deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval W) *
          ‖Y‖ / predictionRadius row N lval W ^ 2)) •
          crossPos (predictionGradRadius row N lval W)
            (crossPos (rieszKernel α Y) W) := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hBdiff : DifferentiableAt ℝ (predictionRadius row N lval) W := by
    have h1 : ContDiff ℝ (1 : ℕ∞) (predictionRadius row N lval) :=
      (contDiff_predictionRadius row N lval hθ).of_le (by simp)
    exact h1.differentiable (by simp) W
  have hsmdiff : DifferentiableAt ℝ (smoothExtend χ)
      (‖Y‖ / predictionRadius row N lval W) := by
    have h1 : ContDiff ℝ (1 : ℕ∞) (smoothExtend χ) :=
      (contDiff_smoothExtend hχ).of_le (by simp)
    exact h1.differentiable (by simp) _
  -- derivative of the W-section of `predictionQField`
  have hDF : ∀ v : Pos, fderiv ℝ (predictionQField α χ row N lval) (Y, W)
      ((0 : Pos), v) =
      (((deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval W) * ‖Y‖ /
          predictionRadius row N lval W ^ 2) *
          ⟪predictionGradRadius row N lval W, v⟫_ℝ) •
          crossPos (rieszKernel α Y) W) +
        (1 - smoothExtend χ (‖Y‖ / predictionRadius row N lval W)) •
          crossPos (rieszKernel α Y) v := by
    intro v
    have hlineW : HasDerivAt (fun t : ℝ => W + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        have h := (hasDerivAt_id (0 : ℝ)).smul_const v
        simpa using h
      have h2 := h1.const_add W
      simpa [add_comm] using h2
    have hBline : HasDerivAt (fun t : ℝ => predictionRadius row N lval (W + t • v))
        (fderiv ℝ (predictionRadius row N lval) W v) 0 :=
      hasDerivAt_line_comp hBdiff v
    have hRline : HasDerivAt
        (fun t : ℝ => ‖Y‖ / predictionRadius row N lval (W + t • v))
        (-(‖Y‖ / predictionRadius row N lval W ^ 2) *
          fderiv ℝ (predictionRadius row N lval) W v) 0 := by
      have hnum : HasDerivAt (fun _ : ℝ => ‖Y‖) 0 0 := hasDerivAt_const (0 : ℝ) ‖Y‖
      have hdiv := hnum.div hBline (by
        simpa using hBpos.ne')
      convert hdiv using 1
      simp only [zero_smul, add_zero]
      field_simp [hBpos.ne']
      ring
    have hsmline : HasDerivAt
        (fun t : ℝ => smoothExtend χ (‖Y‖ / predictionRadius row N lval (W + t • v)))
        (deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval W) *
          (-(‖Y‖ / predictionRadius row N lval W ^ 2) *
            fderiv ℝ (predictionRadius row N lval) W v)) 0 := by
      have hsm_at : HasDerivAt (smoothExtend χ)
          (deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval (W + (0 : ℝ) • v)))
          (‖Y‖ / predictionRadius row N lval (W + (0 : ℝ) • v)) := by
        simpa using hsmdiff.hasDerivAt
      have hcomp := hsm_at.comp (0 : ℝ) hRline
      convert hcomp using 1
      · funext t; rfl
      · simp only [zero_smul, add_zero]
    have hAline : HasDerivAt
        (fun t : ℝ => 1 - smoothExtend χ (‖Y‖ / predictionRadius row N lval (W + t • v)))
        ((deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval W) * ‖Y‖ /
          predictionRadius row N lval W ^ 2) *
            fderiv ℝ (predictionRadius row N lval) W v) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsmline
      convert h using 1
      ring
    have hcrossdiff : DifferentiableAt ℝ
        (fun W' : Pos => crossPos (rieszKernel α Y) W') W :=
      (crossPosLeftL (rieszKernel α Y)).differentiableAt
    have hCline : HasDerivAt
        (fun t : ℝ => crossPos (rieszKernel α Y) (W + t • v))
        (crossPos (rieszKernel α Y) v) 0 := by
      have h := hasDerivAt_line_comp hcrossdiff v
      have hlin : HasFDerivAt (fun W' : Pos => crossPos (rieszKernel α Y) W')
          (crossPosLeftL (rieszKernel α Y)) W :=
        (crossPosLeftL (rieszKernel α Y)).hasFDerivAt
      have hf : fderiv ℝ (fun W' : Pos => crossPos (rieszKernel α Y) W') W =
          crossPosLeftL (rieszKernel α Y) := hlin.fderiv
      rw [hf] at h
      simpa [crossPosLeftL] using h
    have hprod := hAline.smul hCline
    have hFline : HasDerivAt
        (fun t : ℝ => predictionQField α χ row N lval (Y, W + t • v))
        (((deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval W) * ‖Y‖ /
          predictionRadius row N lval W ^ 2) *
            fderiv ℝ (predictionRadius row N lval) W v) •
            crossPos (rieszKernel α Y) W +
          (1 - smoothExtend χ (‖Y‖ / predictionRadius row N lval W)) •
            crossPos (rieszKernel α Y) v) 0 := by
      convert hprod using 1
      · funext t; rfl
      · simp only [zero_smul, add_zero]
        rw [add_comm]
    have hFdiff : DifferentiableAt ℝ (predictionQField α χ row N lval) (Y, W) := by
      have hcd := contDiff_predictionQField (α := α) hχ row hN hl
      have h1 : ContDiff ℝ (1 : ℕ∞) (predictionQField α χ row N lval) :=
        hcd.of_le (by simp)
      exact h1.differentiable (by simp) (Y, W)
    have hlineF := fderiv_apply_eq_deriv_line hFdiff ((0 : Pos), v)
    have hfunline : (fun t : ℝ => predictionQField α χ row N lval
        ((Y, W) + t • ((0 : Pos), v))) =
        fun t : ℝ => predictionQField α χ row N lval (Y, W + t • v) := by
      funext t; congr 1; ext <;> simp
    rw [hlineF, hfunline, hFline.deriv]
    rw [predictionRadius_fderiv_eq_inner row hN hl W v]
  have hcurl := curlSecond_eq_of_fderiv_second_apply
    (predictionQField α χ row N lval) (Y, W)
    (1 - smoothExtend χ (‖Y‖ / predictionRadius row N lval W))
    (deriv (smoothExtend χ) (‖Y‖ / predictionRadius row N lval W) * ‖Y‖ /
      predictionRadius row N lval W ^ 2)
    (predictionGradRadius row N lval W) (crossPos (rieszKernel α Y) W) (rieszKernel α Y) hDF
  rw [predictionQ_eq_formula χ row N lval hN hl Y W, hcurl]
  simp only [smul_add, smul_smul]
  module

end RieszChaos
