module

public import RieszChaos.Proofs.RegKernel1

/-!
# Regularised field: derivative, bound and joint continuity (JOB 1b)

For `t ∈ [0,T+1]`, the regularised field `E^R_t(x) = ∫ ρ_t(y) K^R(x - y) dy` is `C¹` in `x`
with derivative `rkFieldDeriv`, which has operator norm at most `D` (the sup of `DK^R`), and
`(t,x) ↦ rkFieldDeriv α χ R f t x` is jointly continuous on `[0,T+1] × Pos`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.Proofs

/-- The derivative of the regularised field `x ↦ E^R_t(x)`:
`∫ ρ_t(y) DK^R(x - y) dy` (TeX 389–393). -/
noncomputable def rkFieldDeriv (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (x : Pos) : Pos →L[ℝ] Pos :=
  ∫ y : Pos, spatialDensity f t y • fderiv ℝ (regularisedKernel α χ R) (x - y)

/-- The regularised field is differentiable in `x` with derivative `rkFieldDeriv`
(dominated differentiation under the integral sign). -/
theorem rk_field_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    HasFDerivAt (fun y : Pos => regularisedRieszField α χ R f t y)
      (rkFieldDeriv α χ R f t x) x := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hρc : Continuous (spatialDensity f t) := spatialDensity_continuous hbase.toC2 ht
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    pr_spatialDensity_integrable hbase.toC2 ht
  have hKc : Continuous (regularisedKernel α χ R) := hK.continuous
  have hKb := pr_regKernel_bound hα hχ hR
  have hDc : Continuous (fderiv ℝ (regularisedKernel α χ R)) :=
    hK.continuous_fderiv one_ne_zero
  have hKd : ∀ w : Pos, HasFDerivAt (regularisedKernel α χ R)
      (fderiv ℝ (regularisedKernel α χ R) w) w := fun w =>
    ((hK.differentiable (by norm_num)) w).hasFDerivAt
  unfold rkFieldDeriv regularisedRieszField
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x y => spatialDensity f t y • regularisedKernel α χ R (x - y))
    (F' := fun x y => spatialDensity f t y • fderiv ℝ (regularisedKernel α χ R) (x - y))
    (x₀ := x) (s := univ) (bound := fun y => D * ‖spatialDensity f t y‖)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_)
  · exact Filter.Eventually.of_forall fun x' =>
      ((hρc.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  · refine Integrable.mono' (hρI.norm.mul_const (R ^ (-α))) ?_ ?_
    · exact (hρc.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)
  · exact (hρc.smul (hDc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    rw [norm_smul, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
  · exact hρI.norm.const_mul D
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    have hsub : HasFDerivAt (fun w : Pos => w - y) (ContinuousLinearMap.id ℝ Pos) x' :=
      (hasFDerivAt_id x').sub_const y
    have h1 := HasFDerivAt.comp x' (g := regularisedKernel α χ R)
      (f := fun w : Pos => w - y) (hKd ((fun w : Pos => w - y) x')) hsub
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_smul (spatialDensity f t y)

/-- Uniform bound on the derivative of the regularised field, for `t ∈ [0,T+1]`:
the norm is at most the uniform bound `D` on `DK^R`. -/
theorem rk_field_fderiv_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : Pos, ‖rkFieldDeriv α χ R f t x‖ ≤ D := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    pr_spatialDensity_integrable hbase.toC2 ht
  have hρ0 : ∀ y, 0 ≤ spatialDensity f t y := fun y => pr_spatialDensity_nonneg hbase.toC2 ht y
  refine ⟨D, hD0, fun x => ?_⟩
  unfold rkFieldDeriv
  have hint := norm_integral_le_of_norm_le (μ := volume)
    (f := fun y : Pos => spatialDensity f t y • fderiv ℝ (regularisedKernel α χ R) (x - y))
    (g := fun y => D * spatialDensity f t y)
    (hρI.const_mul _) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD (x - y)) (hρ0 y))
  rw [integral_const_mul, pr_spatialDensity_integral hbase.toC2 ht, mul_one] at hint
  exact hint

/-- Joint continuity of the derivative of the regularised field on `[0,T+1] × Pos`. -/
theorem rk_field_fderiv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => rkFieldDeriv α χ R f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  obtain ⟨W, C, hC0, hWint, hWb, -⟩ := exists_spatialMajorant hbase.toC2
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hDc : Continuous (fderiv ℝ (regularisedKernel α χ R)) :=
    hK.continuous_fderiv one_ne_zero
  unfold rkFieldDeriv
  refine continuousOn_of_dominated (bound := fun y => D * W y) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((spatialDensity_continuous hbase.toC2 hp.1).smul
      (hDc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, mul_comm D]
    have h1 : ‖spatialDensity f p.1 y‖ ≤ W y := by
      rw [Real.norm_eq_abs]
      exact hWb p.1 hp.1 y
    exact mul_le_mul h1 (hD _) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact hWint.const_mul D
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      (spatialDensity_continuousOn hbase.toC2).comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hDK : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (regularisedKernel α χ R) (p.2 - y))
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      (hDc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hDK

end RieszChaos.Proofs

end
