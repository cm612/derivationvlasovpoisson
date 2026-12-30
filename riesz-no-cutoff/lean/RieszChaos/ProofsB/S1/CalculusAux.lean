module

public import RieszChaos.ProofsB.S1.SmoothExtend
public import RieszChaos.ProofsB.S1.RadiusGrad
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Differentiability helpers for the explicit `Q_l` formula
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

/-- Fréchet derivative of the Euclidean norm away from the origin. -/
lemma hasFDerivAt_norm_pos {Y : Pos} (hY : Y ≠ 0) :
    HasFDerivAt (fun Y : Pos => ‖Y‖) ((‖Y‖)⁻¹ • innerSL ℝ Y) Y := by
  have hsq : HasFDerivAt (fun Y : Pos => ‖Y‖ ^ 2) (2 • innerSL ℝ Y) Y :=
    (hasStrictFDerivAt_norm_sq Y).hasFDerivAt
  have hpos : 0 < ‖Y‖ ^ 2 := by
    have := norm_pos_iff.mpr hY
    positivity
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt s) (1 / (2 * Real.sqrt (‖Y‖ ^ 2))) (‖Y‖ ^ 2) :=
    Real.hasDerivAt_sqrt hpos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt (f := fun Y : Pos => ‖Y‖ ^ 2) Y hsq
  have hreal : Real.sqrt (‖Y‖ ^ 2) = ‖Y‖ := Real.sqrt_sq (norm_nonneg Y)
  convert hcomp using 1
  · funext Y'
    exact (Real.sqrt_sq (norm_nonneg Y')).symm
  · ext v
    simp [hreal]
    ring

lemma hasFDerivAt_predictionRadius (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W : Pos) :
    HasFDerivAt (predictionRadius row N lval)
      (innerSL ℝ (predictionGradRadius row N lval W)) W := by
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have h1 : ContDiff ℝ (1 : ℕ∞) (predictionRadius row N lval) :=
    (contDiff_predictionRadius row N lval hθ).of_le (by simp)
  have hdiff : DifferentiableAt ℝ (predictionRadius row N lval) W :=
    h1.differentiable (by simp) W
  have hclm : fderiv ℝ (predictionRadius row N lval) W =
      innerSL ℝ (predictionGradRadius row N lval W) := by
    ext v
    rw [predictionRadius_fderiv_eq_inner row hN hl W v]
    rfl
  rw [← hclm]
  exact hdiff.hasFDerivAt

lemma differentiableAt_predictionGradRadius (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (W : Pos) :
    DifferentiableAt ℝ (predictionGradRadius row N lval) W := by
  have hderiv : HasDerivAt (fun r => 2 * predScalarDeriv row N lval r)
      (2 * predScalarDeriv2 row N lval (‖W‖ ^ 2)) (‖W‖ ^ 2) := by
    have h := hasDerivAt_predScalarDeriv row hN hl (by positivity : 0 ≤ ‖W‖ ^ 2)
    simpa using h.const_mul (2 : ℝ)
  have hs : HasFDerivAt (fun W : Pos => ‖W‖ ^ 2) (2 • innerSL ℝ W) W :=
    (hasStrictFDerivAt_norm_sq W).hasFDerivAt
  have hc : HasFDerivAt (fun W : Pos => 2 * predScalarDeriv row N lval (‖W‖ ^ 2))
      ((2 * predScalarDeriv2 row N lval (‖W‖ ^ 2)) • (2 • innerSL ℝ W)) W :=
    hderiv.comp_hasFDerivAt (f := fun W : Pos => ‖W‖ ^ 2) (x := W) hs
  have hid : HasFDerivAt (fun W : Pos => W) (ContinuousLinearMap.id ℝ Pos) W :=
    hasFDerivAt_id W
  have hprod := hc.smul hid
  have hfun : predictionGradRadius row N lval =
      (fun W : Pos => 2 * predScalarDeriv row N lval (‖W‖ ^ 2)) • (fun W : Pos => W) := by
    funext W; rfl
  rw [hfun]
  exact hprod.differentiableAt


lemma differentiableAt_crossPos_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → Pos} {p : E}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    DifferentiableAt ℝ (fun q => crossPos (u q) (v q)) p := by
  rw [differentiableAt_piLp (p := (2 : ENNReal))]
  intro i
  have hu_coord : ∀ j : Fin 3, DifferentiableAt ℝ (fun x => (u x).ofLp j) p :=
    fun j => (differentiableAt_piLp (p := (2 : ENNReal))).mp hu j
  have hv_coord : ∀ j : Fin 3, DifferentiableAt ℝ (fun x => (v x).ofLp j) p :=
    fun j => (differentiableAt_piLp (p := (2 : ENNReal))).mp hv j
  fin_cases i
  · change DifferentiableAt ℝ (fun x => (u x).ofLp 1 * (v x).ofLp 2 -
      (u x).ofLp 2 * (v x).ofLp 1) p
    exact (hu_coord 1).mul (hv_coord 2) |>.sub ((hu_coord 2).mul (hv_coord 1))
  · change DifferentiableAt ℝ (fun x => (u x).ofLp 2 * (v x).ofLp 0 -
      (u x).ofLp 0 * (v x).ofLp 2) p
    exact (hu_coord 2).mul (hv_coord 0) |>.sub ((hu_coord 0).mul (hv_coord 2))
  · change DifferentiableAt ℝ (fun x => (u x).ofLp 0 * (v x).ofLp 1 -
      (u x).ofLp 1 * (v x).ofLp 0) p
    exact (hu_coord 0).mul (hv_coord 1) |>.sub ((hu_coord 1).mul (hv_coord 0))

lemma hasDerivAt_crossPos {u v : ℝ → Pos} {u' v' : Pos} {t0 : ℝ}
    (hu : HasDerivAt u u' t0) (hv : HasDerivAt v v' t0) :
    HasDerivAt (fun t => crossPos (u t) (v t))
      (crossPos u' (v t0) + crossPos (u t0) v') t0 := by
  let e : Pos ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hu_coord : ∀ j : Fin 3, HasDerivAt (fun t => (u t).ofLp j) (u' j) t0 := by
    intro j
    have hcomp : HasDerivAt (fun t => e (u t)) (e u') t0 :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t0 hu
    have hpi := (hasDerivAt_pi.mp hcomp) j
    simpa [e] using hpi
  have hv_coord : ∀ j : Fin 3, HasDerivAt (fun t => (v t).ofLp j) (v' j) t0 := by
    intro j
    have hcomp : HasDerivAt (fun t => e (v t)) (e v') t0 :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t0 hv
    have hpi := (hasDerivAt_pi.mp hcomp) j
    simpa [e] using hpi
  have hcoord : HasDerivAt (fun t => e (crossPos (u t) (v t)))
      (e (crossPos u' (v t0) + crossPos (u t0) v')) t0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h := ((hu_coord 1).mul (hv_coord 2)).sub ((hu_coord 2).mul (hv_coord 1))
      convert h using 1
      · funext t; simp [e, crossPos_apply]
      · simp [e, crossPos_apply]; ring
    · have h := ((hu_coord 2).mul (hv_coord 0)).sub ((hu_coord 0).mul (hv_coord 2))
      convert h using 1
      · funext t; simp [e, crossPos_apply]
      · simp [e, crossPos_apply]; ring
    · have h := ((hu_coord 0).mul (hv_coord 1)).sub ((hu_coord 1).mul (hv_coord 0))
      convert h using 1
      · funext t; simp [e, crossPos_apply]
      · simp [e, crossPos_apply]; ring
  have hback : HasDerivAt (fun t => e.symm (e (crossPos (u t) (v t))))
      (e.symm (e (crossPos u' (v t0) + crossPos (u t0) v'))) t0 :=
    e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t0 hcoord
  have hfun : (fun t => e.symm (e (crossPos (u t) (v t)))) =
      fun t => crossPos (u t) (v t) := by
    funext t
    exact e.symm_apply_apply _
  have hderiv : e.symm (e (crossPos u' (v t0) + crossPos (u t0) v')) =
      crossPos u' (v t0) + crossPos (u t0) v' :=
    e.symm_apply_apply _
  rw [hfun, hderiv] at hback
  exact hback

end RieszChaos
