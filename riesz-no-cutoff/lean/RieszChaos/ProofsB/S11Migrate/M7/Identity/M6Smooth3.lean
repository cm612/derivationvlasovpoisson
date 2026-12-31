module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6Smooth2
public import RieszChaos.ProofsB.FlatRieszFlowPotential

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos
open RieszChaos.FlatM4

namespace RieszChaos.ProofsB.S11Migrate.M7.M6Smooth

lemma exists_spatialDensity_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ R := by
  obtain ⟨C, hC, hbound⟩ := schwartz_value_bound hf
  have h4 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  set I4 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) with hI4
  have hI4_nonneg : 0 ≤ I4 := integral_nonneg fun v => by positivity
  refine ⟨C * I4, mul_nonneg hC hI4_nonneg, ?_⟩
  intro t ht x
  have hint := hf.classical.spatialDensity_integrable t ht x
  have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
    intro v
    have h := hbound t ht (x, v)
    have hle := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 4)
    calc ‖f t (x, v)‖ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hle hC
  have hmain : ‖spatialDensity f t x‖ ≤ ∫ v : Pos, C * (1 + ‖v‖ ^ 2) ^ (-4 : ℝ) := by
    unfold spatialDensity
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hint.norm (h4.const_mul C) hpt)
  rw [Real.norm_eq_abs] at hmain
  refine hmain.trans_eq ?_
  rw [integral_const_mul, hI4]

lemma rieszField_eq_near_add_far {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcSmooth α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    rieszField α f t x =
      (∫ z : Pos, spatialDensity f t (x - z) • rkNear α z) +
      (∫ y : Pos, spatialDensity f t y • rkFar α (x - y)) := by
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound hf
  have hρint : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    (hf.classical.integrable t ht).integral_prod_left
  have hρcont : Continuous (fun y : Pos => spatialDensity f t y) :=
    spatialDensity_continuous hf ht
  have hN : Integrable (fun y : Pos => spatialDensity f t y • rkNear α (x - y)) := by
    have hboundN : Integrable (fun y : Pos => R * ‖rkNear α (x - y)‖) (volume : Measure Pos) :=
      ((integrable_rkNear hα.lt_three).comp_sub_left x).norm.const_mul R
    refine hboundN.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkNear α (x - y)) (volume : Measure Pos) :=
        ((measurable_rkNear α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR t ht y) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
  have hF : Integrable (fun y : Pos => spatialDensity f t y • rkFar α (x - y)) := by
    have hboundF : Integrable (fun y : Pos => ‖spatialDensity f t y‖ * B) (volume : Measure Pos) :=
      hρint.norm.mul_const B
    refine hboundF.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (x - y)) (volume : Measure Pos) :=
        ((measurable_rkFar α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
  have hsplit : rieszField α f t x =
      (∫ y : Pos, spatialDensity f t y • rkNear α (x - y)) +
      (∫ y : Pos, spatialDensity f t y • rkFar α (x - y)) := by
    rw [← integral_add hN hF]
    unfold rieszField
    apply integral_congr_ae
    filter_upwards with y
    rw [← smul_add, rkNear_add_rkFar]
  rw [hsplit]
  have hsub : ∀ y : Pos, x - (x - y) = y := fun y => by abel
  have hEqN : (∫ y : Pos, spatialDensity f t y • rkNear α (x - y)) =
      ∫ z : Pos, spatialDensity f t (x - z) • rkNear α z := by
    simpa [hsub] using (integral_sub_left_eq_self
      (fun z : Pos => spatialDensity f t (x - z) • rkNear α z)
      (volume : Measure Pos) x)
  rw [hEqN]


end RieszChaos.ProofsB.S11Migrate.M7.M6Smooth
