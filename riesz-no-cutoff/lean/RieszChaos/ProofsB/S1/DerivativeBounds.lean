module

public import RieszChaos.ProofsB.S1.Pointwise
public import RieszChaos.ProofsB.S1.CalculusAux

/-!
# First derivative bounds for `Q_l` (TeX 1432-1436)
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

lemma predictionRadius_fderiv_le (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W v : Pos),
      ‖fderiv ℝ (predictionRadius row N lval) W v‖ ≤
        C * predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ * ‖v‖ := by
  have hp_pos : 0 < predictionP row := predictionP_pos_s1 hd
  refine ⟨predictionP row, hp_pos.le, ?_⟩
  intro W v
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W :=
    predictionRho_pos row N lval W hθ
  have hinner : |⟪predictionGradRadius row N lval W, v⟫_ℝ| ≤
      ‖predictionGradRadius row N lval W‖ * ‖v‖ :=
    abs_real_inner_le_norm _ _
  have hgrad := predictionGradRadius_norm_le row hd hN hl hlh W
  rw [predictionRadius_fderiv_eq_inner row hN hl W v, Real.norm_eq_abs]
  calc |⟪predictionGradRadius row N lval W, v⟫_ℝ|
      ≤ ‖predictionGradRadius row N lval W‖ * ‖v‖ := hinner
    _ ≤ (predictionP row * predictionRadius row N lval W /
          predictionRho row N lval W) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right hgrad (norm_nonneg v)
    _ = predictionP row * predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ * ‖v‖ := by
        rw [div_eq_mul_inv]

lemma differentiableAt_predictionQ_of_ne_zero {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W : Pos) (hY : Y ≠ 0) :
    DifferentiableAt ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) (Y, W) := by
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hfun : (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2) =
      fun p : Pos × Pos =>
        (1 - smoothExtend χ (‖p.1‖ / predictionRadius row N lval p.2)) • rieszKernel α p.1 +
          ((1 / 2 : ℝ) * (deriv (smoothExtend χ) (‖p.1‖ / predictionRadius row N lval p.2) *
            ‖p.1‖ / predictionRadius row N lval p.2 ^ 2)) •
            crossPos (predictionGradRadius row N lval p.2)
              (crossPos (rieszKernel α p.1) p.2) := by
    funext p
    exact predictionQ_eq_explicit hχ row hN hl p.1 p.2
  rw [hfun]
  have hfst : DifferentiableAt ℝ (fun p : Pos × Pos => p.1) (Y, W) :=
    (hasFDerivAt_fst (𝕜 := ℝ) : HasFDerivAt (fun p : Pos × Pos => p.1)
      (ContinuousLinearMap.fst ℝ Pos Pos) (Y, W)).differentiableAt
  have hsnd : DifferentiableAt ℝ (fun p : Pos × Pos => p.2) (Y, W) :=
    (hasFDerivAt_snd (𝕜 := ℝ) : HasFDerivAt (fun p : Pos × Pos => p.2)
      (ContinuousLinearMap.snd ℝ Pos Pos) (Y, W)).differentiableAt
  have hnorm : DifferentiableAt ℝ (fun p : Pos × Pos => ‖p.1‖) (Y, W) :=
    ((hasFDerivAt_norm_pos hY).comp (Y, W) hasFDerivAt_fst).differentiableAt
  have hBfun : DifferentiableAt ℝ
      (fun p : Pos × Pos => predictionRadius row N lval p.2) (Y, W) :=
    ((hasFDerivAt_predictionRadius row hN hl W).comp (Y, W) hasFDerivAt_snd).differentiableAt
  have hr : DifferentiableAt ℝ
      (fun p : Pos × Pos => ‖p.1‖ / predictionRadius row N lval p.2) (Y, W) := by
    have hinv : DifferentiableAt ℝ
        (fun p : Pos × Pos => (predictionRadius row N lval p.2)⁻¹) (Y, W) :=
      hBfun.inv hBpos.ne'
    convert hnorm.mul hinv using 1
    funext p
    rfl
  have hsm : DifferentiableAt ℝ
      (fun p : Pos × Pos => smoothExtend χ (‖p.1‖ / predictionRadius row N lval p.2)) (Y, W) :=
    (differentiableAt_smoothExtend hχ _).comp
      (f := fun p : Pos × Pos => ‖p.1‖ / predictionRadius row N lval p.2) (x := (Y, W)) hr
  have ha : DifferentiableAt ℝ
      (fun p : Pos × Pos => 1 - smoothExtend χ (‖p.1‖ / predictionRadius row N lval p.2)) (Y, W) :=
    (differentiableAt_const (1 : ℝ)).sub hsm
  have hKdiff : DifferentiableAt ℝ (rieszKernel α) Y :=
    (contDiffAt_rieszKernel α hY).differentiableAt (by simp)
  have hKcomp : DifferentiableAt ℝ (fun p : Pos × Pos => rieszKernel α p.1) (Y, W) :=
    hKdiff.comp (f := fun p : Pos × Pos => p.1) (x := (Y, W)) hfst
  have hfp : DifferentiableAt ℝ
      (fun p : Pos × Pos => deriv (smoothExtend χ)
        (‖p.1‖ / predictionRadius row N lval p.2)) (Y, W) :=
    (differentiableAt_deriv_smoothExtend hχ _).comp
      (f := fun p : Pos × Pos => ‖p.1‖ / predictionRadius row N lval p.2) (x := (Y, W)) hr
  have hcoef : DifferentiableAt ℝ
      (fun p : Pos × Pos => (1 / 2 : ℝ) * (deriv (smoothExtend χ)
        (‖p.1‖ / predictionRadius row N lval p.2) *
          ‖p.1‖ / predictionRadius row N lval p.2 ^ 2)) (Y, W) := by
    have hnum : DifferentiableAt ℝ
        (fun p : Pos × Pos => (1 / 2 : ℝ) * (deriv (smoothExtend χ)
          (‖p.1‖ / predictionRadius row N lval p.2) * ‖p.1‖)) (Y, W) := by
      have h1 : DifferentiableAt ℝ
          (fun p : Pos × Pos => (1 / 2 : ℝ) * deriv (smoothExtend χ)
            (‖p.1‖ / predictionRadius row N lval p.2)) (Y, W) :=
        (differentiableAt_const (1 / 2 : ℝ)).mul hfp
      convert h1.mul hnorm using 1
      funext p; simp only [Pi.mul_apply]; ring
    have hden : DifferentiableAt ℝ
        (fun p : Pos × Pos => predictionRadius row N lval p.2 ^ 2) (Y, W) := by
      have hmul := hBfun.mul hBfun
      convert hmul using 1
      funext p; simp only [Pi.mul_apply, pow_two]
    have hinv : DifferentiableAt ℝ
        (fun p : Pos × Pos => (predictionRadius row N lval p.2 ^ 2)⁻¹) (Y, W) :=
      hden.inv (by positivity)
    convert hnum.mul hinv using 1
    funext p
    simp only [Pi.mul_apply, div_eq_mul_inv]
    ring
  have hgradcomp : DifferentiableAt ℝ
      (fun p : Pos × Pos => predictionGradRadius row N lval p.2) (Y, W) :=
    (differentiableAt_predictionGradRadius row hN hl W).comp
      (f := fun p : Pos × Pos => p.2) (x := (Y, W)) hsnd
  have hcross0 : DifferentiableAt ℝ
      (fun p : Pos × Pos => crossPos (rieszKernel α p.1) p.2) (Y, W) :=
    differentiableAt_crossPos_comp hKcomp hsnd
  have hcross1 : DifferentiableAt ℝ
      (fun p : Pos × Pos => crossPos (predictionGradRadius row N lval p.2)
        (crossPos (rieszKernel α p.1) p.2)) (Y, W) :=
    differentiableAt_crossPos_comp hgradcomp hcross0
  convert (ha.smul hKcomp).add (hcoef.smul hcross1) using 1

end RieszChaos
