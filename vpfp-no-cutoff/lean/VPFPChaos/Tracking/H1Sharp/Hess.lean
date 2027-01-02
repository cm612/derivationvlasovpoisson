module

public import VPFPChaos.Hierarchy.EnergyStatic

/-!
# H1Sharp: second derivative of `log w` along a direction
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set Function
open scoped NNReal ENNReal
open VPFPChaos.Hierarchy

namespace VPFPChaos.Tracking.H1Sharp

variable {k : ℕ}

/-- `∂²_P w = w (∂²_P log w + (∂_P log w)²)`. -/
lemma trkH1s_hess_log {w : (Fin k → Phase) → ℝ} (hw : ContDiff ℝ 2 w) (hw0 : ∀ z, 0 < w z)
    (z P : Fin k → Phase) :
    fderiv ℝ (fderiv ℝ w) z P P = w z * (fderiv ℝ (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P) z P
      + ((w z)⁻¹ * fderiv ℝ w z P) ^ 2) := by
  have hfun : (fun y => fderiv ℝ (fun y' => Real.log (w y')) y P)
      = fun y => (w y)⁻¹ * fderiv ℝ w y P :=
    funext fun y => fderiv_log_apply hw hw0 y P
  rw [hfun]
  have hwd : DifferentiableAt ℝ w z := hw.differentiable (by norm_num) z
  have hA : HasFDerivAt (fun y => (w y)⁻¹) (-(w z ^ 2)⁻¹ • fderiv ℝ w z) z :=
    ((hasFDerivAt_inv (hw0 z).ne').comp z hwd.hasFDerivAt).congr_fderiv (by ext v; simp; ring)
  have hAd : fderiv ℝ (fun y => (w y)⁻¹) z P = -(w z ^ 2)⁻¹ * fderiv ℝ w z P := by
    rw [hA.fderiv]; simp
  have hBd : DifferentiableAt ℝ (fun y => fderiv ℝ w y P) z :=
    ((contDiff_fderiv_apply_const hw P).differentiable (by norm_num)) z
  have hBv : fderiv ℝ (fun y => fderiv ℝ w y P) z P = fderiv ℝ (fderiv ℝ w) z P P :=
    fderiv_apply_const w hw z P P
  rw [fderiv_mul_apply (fun y => (w y)⁻¹) (fun y => fderiv ℝ w y P) z P (hA.differentiableAt) hBd,
    hAd, hBv]
  have hw0' : w z ≠ 0 := (hw0 z).ne'
  field_simp
  ring

end VPFPChaos.Tracking.H1Sharp
