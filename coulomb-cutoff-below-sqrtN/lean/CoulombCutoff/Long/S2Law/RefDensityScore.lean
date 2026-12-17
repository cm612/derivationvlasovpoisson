module

public import CoulombCutoff.Short.S2Log.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The score of a positive density in terms of its derivatives (rev3 `eq:score`; node B.2.8)

Generic bounds on `ψ_t = ∇_v log g_t` (`score g t`, S2Log/Defs) for a positive `C²` density,
used for `eq:score` of rev3 (L551-554):
* `score_eq_toDual_symm_smul`: `ψ_t = g_t⁻¹ ∂_v g_t` (Riesz representative);
* `norm_score_le_div`: `|ψ_t| ≤ |∇g_t| / g_t`;
* `norm_fderiv_score_le`: `|∇ψ_t| ≤ |∇²g_t| / g_t + (|∇g_t| / g_t)²`.

Differs from the paper: none (the paper uses these identities implicitly).

Main declarations: `velocityRiesz`, `score_eq_toDual_symm_smul`, `norm_score_le_div`,
`norm_fderiv_score_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

variable {g : ℝ → Phase → ℝ} {t : ℝ}

/-- The velocity restriction `A ↦ A ∘ inr` of a linear form on `ℝ⁶` followed by the Riesz map. -/
noncomputable def velocityRiesz : (Phase →L[ℝ] ℝ) →L[ℝ] Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inr ℝ Pos Pos))

/-- `velocityRiesz A` is the Riesz representative of `A ∘ inr`. -/
theorem velocityRiesz_apply (A : Phase →L[ℝ] ℝ) :
    velocityRiesz A =
      (InnerProductSpace.toDual ℝ Pos).symm (A.comp (ContinuousLinearMap.inr ℝ Pos Pos)) := rfl

/-- `‖velocityRiesz A‖ ≤ ‖A‖`. -/
theorem norm_velocityRiesz_apply_le (A : Phase →L[ℝ] ℝ) : ‖velocityRiesz A‖ ≤ ‖A‖ := by
  rw [velocityRiesz_apply, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_inr, mul_one]

/-- `ψ_t(z) = g_t(z)⁻¹ ∂_v g_t(z)` (as a Riesz representative). -/
theorem score_eq_toDual_symm_smul {z : Phase} (hd : DifferentiableAt ℝ (g t) z)
    (hp : 0 < g t z) :
    score g t z = velocityRiesz ((g t z)⁻¹ • fderiv ℝ (g t) z) := by
  obtain ⟨x, v⟩ := z
  have h1 : HasFDerivAt (fun v : Pos => g t (x, v))
      ((fderiv ℝ (g t) (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
    hd.hasFDerivAt.comp v ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  have h2 := h1.log hp.ne'
  show (InnerProductSpace.toDual ℝ Pos).symm
    (fderiv ℝ (fun v : Pos => Real.log (g t (x, v))) v) = _
  rw [h2.fderiv, velocityRiesz_apply]
  rfl

/-- `|ψ_t| ≤ |∇g_t| / g_t`. -/
theorem norm_score_le_div {z : Phase} (hd : DifferentiableAt ℝ (g t) z) (hp : 0 < g t z) :
    ‖score g t z‖ ≤ ‖fderiv ℝ (g t) z‖ / g t z := by
  rw [score_eq_toDual_symm_smul hd hp]
  refine (norm_velocityRiesz_apply_le _).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp), inv_mul_eq_div]

/-- `|∇ψ_t| ≤ |∇²g_t| / g_t + (|∇g_t| / g_t)²` for a positive `C²` density `g_t`. -/
theorem norm_fderiv_score_le (hC2 : ContDiff ℝ 2 (g t)) (hp : ∀ z, 0 < g t z) (z : Phase) :
    ‖fderiv ℝ (score g t) z‖ ≤
      ‖iteratedFDeriv ℝ 2 (g t) z‖ / g t z + (‖fderiv ℝ (g t) z‖ / g t z) ^ 2 := by
  have hd : Differentiable ℝ (g t) := hC2.differentiable (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ (g t)) :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : score g t = fun y => velocityRiesz ((g t y)⁻¹ • fderiv ℝ (g t) y) :=
    funext fun y => score_eq_toDual_symm_smul (hd y) (hp y)
  have hinv : HasFDerivAt (fun y => (g t y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g t z ^ 2)⁻¹)).comp (fderiv ℝ (g t) z)) z :=
    (hasFDerivAt_inv (hp z).ne').comp z (hd z).hasFDerivAt
  have hM := hinv.smul (hdd z).hasFDerivAt
  have hS : HasFDerivAt (fun y => velocityRiesz ((g t y)⁻¹ • fderiv ℝ (g t) y)) _ z :=
    velocityRiesz.hasFDerivAt.comp z hM
  rw [e, hS.fderiv]
  set D2 := fderiv ℝ (fderiv ℝ (g t)) z
  have hD2 : ‖D2‖ = ‖iteratedFDeriv ℝ 2 (g t) z‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  have hgz := hp z
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (norm_velocityRiesz_apply_le _).trans ?_
  rw [IsAddApply.add_apply, IsSMulApply.smul_apply, ContinuousLinearMap.smulRight_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hgz)]
  have h1 : ‖D2 w‖ ≤ ‖iteratedFDeriv ℝ 2 (g t) z‖ * ‖w‖ := hD2 ▸ D2.le_opNorm w
  have h2 : ‖((ContinuousLinearMap.toSpanSingleton ℝ (-(g t z ^ 2)⁻¹)).comp
      (fderiv ℝ (g t) z)) w‖ ≤ (g t z ^ 2)⁻¹ * ‖fderiv ℝ (g t) z‖ * ‖w‖ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, norm_smul,
      norm_neg, norm_inv, norm_pow, Real.norm_eq_abs (g t z), abs_of_pos hgz, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ (g t) z).le_opNorm w) (by positivity)
  calc (g t z)⁻¹ * ‖D2 w‖ + ‖((ContinuousLinearMap.toSpanSingleton ℝ (-(g t z ^ 2)⁻¹)).comp
        (fderiv ℝ (g t) z)) w‖ * ‖fderiv ℝ (g t) z‖
      ≤ (g t z)⁻¹ * (‖iteratedFDeriv ℝ 2 (g t) z‖ * ‖w‖) +
          (g t z ^ 2)⁻¹ * ‖fderiv ℝ (g t) z‖ * ‖w‖ * ‖fderiv ℝ (g t) z‖ := by
        gcongr
    _ = (‖iteratedFDeriv ℝ 2 (g t) z‖ / g t z + (‖fderiv ℝ (g t) z‖ / g t z) ^ 2) * ‖w‖ := by
        field_simp

end CoulombCutoff
