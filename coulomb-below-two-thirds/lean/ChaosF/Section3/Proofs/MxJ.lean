module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Part F, Section 3: the velocity map `J_a(v) = v/(a²+|v|²)` (FILE MxJ, prefix `mx_`)

Smoothness of `mx_c a` and `mx_J a` and the formula for the differential of `mx_J a`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The scalar `c_a(v) = (a²+|v|²)⁻¹`. -/
noncomputable def mx_c (a : ℝ) (v : Pos) : ℝ := (a ^ 2 + ‖v‖ ^ 2)⁻¹

/-- The map `J_a(v) = c_a(v) v = v/(a²+|v|²)`. -/
noncomputable def mx_J (a : ℝ) (v : Pos) : Pos := mx_c a v • v

lemma mx_c_ne {a : ℝ} (ha : a ≠ 0) (v : Pos) : a ^ 2 + ‖v‖ ^ 2 ≠ 0 := by positivity

lemma mx_c_contDiff {a : ℝ} (ha : a ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (mx_c a) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).inv (mx_c_ne ha)

lemma mx_J_contDiff {a : ℝ} (ha : a ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (mx_J a) :=
  (mx_c_contDiff ha).smul contDiff_id

lemma mx_c_hasFDeriv {a : ℝ} (ha : a ≠ 0) (v : Pos) :
    HasFDerivAt (mx_c a) (-(mx_c a v) ^ 2 • (2 • innerSL ℝ v)) v := by
  have hq : HasFDerivAt (fun y : Pos => a ^ 2 + ‖y‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add (a ^ 2)
  have hc := (hasDerivAt_inv (mx_c_ne ha v)).comp_hasFDerivAt v hq
  convert hc using 1
  · funext y
    simp [mx_c]
  · simp [mx_c]

lemma mx_DJ {a : ℝ} (ha : a ≠ 0) (v w : Pos) :
    fderiv ℝ (mx_J a) v w = mx_c a v • w - (2 * mx_c a v ^ 2 * inner ℝ v w) • v := by
  have hc := mx_c_hasFDeriv ha v
  have hJ : HasFDerivAt (mx_J a)
      (mx_c a v • ContinuousLinearMap.id ℝ Pos + (-(mx_c a v) ^ 2 • (2 • innerSL ℝ v)).smulRight v) v :=
    hc.smul (hasFDerivAt_id v)
  rw [hJ.fderiv]
  simp [innerSL_apply_apply, smul_eq_mul]
  module

end ChaosF.Proofs
