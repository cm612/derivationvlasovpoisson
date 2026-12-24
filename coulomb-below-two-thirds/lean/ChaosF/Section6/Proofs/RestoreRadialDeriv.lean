module
public import ChaosF.Section6.Proofs.PiAdd
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section
namespace ChaosF.S6
open scoped RealInnerProductSpace

/-- Operator norm of the derivative of a homogeneous radial vector field. -/
theorem restore_radial_deriv_norm (x : Pos) (hx : x ≠ 0) (p : ℝ) :
    ‖fderiv ℝ (fun y : Pos => ‖y‖^p • y) x‖ ≤ (1+|p|)*‖x‖^p := by
  have hr := norm_pos_iff.mpr hx
  have hpow : HasFDerivAt (fun x : Pos => ‖x‖^p) ((p*‖x‖^(p-2)) • innerSL ℝ x) x := by
    apply HasStrictFDerivAt.hasFDerivAt
    convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p/2) (by simp [hx]) using 0
    simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    ring_nf
  let L := (p*‖x‖^(p-2)) • innerSL ℝ x
  let A := ‖x‖^p • ContinuousLinearMap.id ℝ Pos
  have hh : HasFDerivAt (fun y : Pos => ‖y‖^p • y) (A + L.smulRight x) x :=
    hpow.smul (hasFDerivAt_id x)
  rw [hh.fderiv]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖A‖ ≤ ‖x‖^p := by
    unfold A
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) ContinuousLinearMap.norm_id_le
  have hL : ‖L.smulRight x‖ = |p| *‖x‖^p := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    unfold L
    rw [norm_smul,innerSL_apply_norm,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [Real.rpow_sub hr,Real.rpow_two]
    field_simp [hr.ne']
  rw [hL]
  exact (add_le_add hA le_rfl).trans_eq (by ring)

end ChaosF.S6
