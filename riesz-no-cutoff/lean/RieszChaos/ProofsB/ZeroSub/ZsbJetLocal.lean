module

public import RieszChaos.ProofsB.ZeroSub.ZsbSmooth
public import RieszChaos.ProofsB.ZeroSub.ZsbSliceMix
public import RieszChaos.ProofsB.ZeroSub.ZsbScoreJet

/-! # Explicit physical kernel derivative bound using local score jets -/
@[expose] public section

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zsb_field_jet_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : ZsbSlice α T f) {χ : ℝ → ℝ} {R D : ℝ}
    (hD : ∀ y, ‖fderiv ℝ (regularisedKernel α χ R) y‖ ≤ D)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ‖rkFieldDeriv α χ R f t x‖ ≤ D := by
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    zsb_pr_spatialDensity_integrable hbase ht
  have hρ0 : ∀ y, 0 ≤ spatialDensity f t y := fun y => zsb_pr_spatialDensity_nonneg hbase ht y
  unfold rkFieldDeriv
  have hint := norm_integral_le_of_norm_le (μ := volume)
    (f := fun y : Pos => spatialDensity f t y • fderiv ℝ (regularisedKernel α χ R) (x - y))
    (g := fun y => D * spatialDensity f t y)
    (hρI.const_mul _) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD (x - y)) (hρ0 y))
  rw [integral_const_mul, zsb_pr_spatialDensity_integral hbase ht, mul_one] at hint
  exact hint

theorem zsb_phys_jet_le {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : ZsbSlice α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {D B L : ℝ} (hD0 : 0 ≤ D) (hD : ∀ y, ‖fderiv ℝ (regularisedKernel α χ R) y‖ ≤ D)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (p : Phase × Phase)
    (hsc : ‖rkScoreDeriv f t p.1‖ ≤ L) (hB : ‖velocityScore f t p.1‖ ≤ B) :
    ‖rkDg α χ R f t p‖ ≤ L * (2 * R ^ (-α)) + B * (2 * D + D) := by
  have hB0 := (norm_nonneg _).trans hB
  have hL := (norm_nonneg _).trans hsc
  have hCg0 : 0 ≤ L * (2 * R ^ (-α)) + B * (2 * D + D) := by positivity
  have hGn := zsb_rk_rkG_norm_le hα hbase hχ hR ht p
  refine ContinuousLinearMap.opNorm_le_bound _ hCg0 (fun v => ?_)
  have hv11 : ‖v.1.1‖ ≤ ‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
  have hv21 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hsd : ‖rkScoreDeriv f t p.1 v.1‖ ≤ L * ‖v‖ :=
    (rk_apply_le hsc v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (by linarith))
  have hDG : ‖rkDG α χ R f t p v‖ ≤ (2 * D + D) * ‖v‖ := by
    rw [rk_rkDG_apply]
    have hnorm : ‖v.1.1 - v.2.1‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans (by linarith)
    have h1 : ‖fderiv ℝ (regularisedKernel α χ R) (p.1.1 - p.2.1) (v.1.1 - v.2.1)‖ ≤
        D * (2 * ‖v‖) :=
      (rk_apply_le (hD _) _).trans (mul_le_mul_of_nonneg_left hnorm hD0)
    have h2 : ‖rkFieldDeriv α χ R f t p.1.1 v.1.1‖ ≤ D * ‖v‖ :=
      (rk_apply_le (zsb_field_jet_le hbase hD t ht _) _).trans (mul_le_mul_of_nonneg_left hv11 hD0)
    calc _ ≤ ‖fderiv ℝ (regularisedKernel α χ R) (p.1.1 - p.2.1) (v.1.1 - v.2.1)‖ +
          ‖rkFieldDeriv α χ R f t p.1.1 v.1.1‖ := norm_sub_le _ _
      _ ≤ D * (2 * ‖v‖) + D * ‖v‖ := add_le_add h1 h2
      _ = (2 * D + D) * ‖v‖ := by ring
  calc ‖rkDg α χ R f t p v‖
      = ‖⟪rkScoreDeriv f t p.1 v.1, rkG α χ R f t p⟫_ℝ +
          ⟪velocityScore f t p.1, rkDG α χ R f t p v⟫_ℝ‖ := by rw [rk_rkDg_apply]
    _ ≤ ‖⟪rkScoreDeriv f t p.1 v.1, rkG α χ R f t p⟫_ℝ‖ +
          ‖⟪velocityScore f t p.1, rkDG α χ R f t p v⟫_ℝ‖ := norm_add_le _ _
    _ ≤ (L * ‖v‖) * (2 * R ^ (-α)) + B * ((2 * D + D) * ‖v‖) :=
        add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul hsd hGn (norm_nonneg _)
            (mul_nonneg (by linarith) (norm_nonneg _))))
          ((norm_inner_le_norm _ _).trans (mul_le_mul hB hDG (norm_nonneg _) hB0))
    _ = (L * (2 * R ^ (-α)) + B * (2 * D + D)) * ‖v‖ := by ring

#print axioms zsb_field_jet_le
#print axioms zsb_phys_jet_le

end RieszChaos.ProofsB
