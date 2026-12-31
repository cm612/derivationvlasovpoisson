module

public import RieszChaos.ProofsB.FlatRieszFlowPotential
public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn1A
public import RieszChaos.ProofsB.SignCore.SglPath

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.FlatM4

lemma idna_exists_spatialDensity_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RieszChaos.ProofsB.SgcPath α T f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ R := by
  obtain ⟨C, hC, hbound⟩ := idna_schwartz_value_bound hf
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

lemma idna_rieszField_eq_near_add_far {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : RieszChaos.ProofsB.SgcPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    rieszField α f t x =
      (∫ z : Pos, spatialDensity f t (x - z) • rkNear α z) +
      (∫ y : Pos, spatialDensity f t y • rkFar α (x - y)) := by
  obtain ⟨R, hR0, hR⟩ := idna_exists_spatialDensity_bound hf
  have hρint : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    (hf.classical.integrable t ht).integral_prod_left
  have hρcont : Continuous (fun y : Pos => spatialDensity f t y) :=
    idna_spatialDensity_continuous hf ht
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

lemma idna_rieszField_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : RieszChaos.ProofsB.SgcPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    HasFDerivAt (fun x' : Pos => rieszField α f t x') (rieszFieldDeriv α f t x) x := by
  let ρ : Pos → ℝ := spatialDensity f t
  let Enear : Pos → Pos := fun x' => ∫ z : Pos, ρ (x' - z) • rkNear α z
  let Efar : Pos → Pos := fun x' => ∫ y : Pos, ρ y • rkFar α (x' - y)
  have hEq : rieszField α f t = fun x' => Enear x' + Efar x' := by
    funext x'
    exact idna_rieszField_eq_near_add_far hα hf ht x'
  obtain ⟨R, hR0, hR⟩ := idna_exists_spatialDensity_bound hf
  obtain ⟨MD, hMD0, hMD⟩ := idna_exists_spatialDensityDeriv_bound hf
  have hρcont : Continuous ρ := idna_spatialDensity_continuous hf ht
  have hρint : Integrable ρ (volume : Measure Pos) :=
    (hf.classical.integrable t ht).integral_prod_left
  let FN : Pos → Pos → Pos := fun x' z => ρ (x' - z) • rkNear α z
  let FN' : Pos → Pos → Pos →L[ℝ] Pos := fun x' z =>
    (spatialDensityDeriv f t (x' - z)).smulRight (rkNear α z)
  have hnear_int : ∀ x', Integrable (FN x') (volume : Measure Pos) := by
    intro x'
    have hboundN : Integrable (fun z : Pos => R * ‖rkNear α z‖) (volume : Measure Pos) :=
      (integrable_rkNear hα.lt_three).norm.const_mul R
    refine hboundN.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun z : Pos => ρ (x' - z)) (volume : Measure Pos) :=
        (hρcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear α z) (volume : Measure Pos) :=
        (measurable_rkNear α).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with z
      rw [show FN x' z = ρ (x' - z) • rkNear α z from rfl, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR t ht (x' - z)) (norm_nonneg _)
  have hnear_deriv : HasFDerivAt Enear
      (∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)) x := by
    have aux0 : Continuous fun p : (Pos →L[ℝ] ℝ) × Pos => p.1.smulRight p.2 :=
      (StrongDual.smulRightL ℝ Pos Pos).continuous₂
    have hDcont : Continuous (fun z : Pos => spatialDensityDeriv f t (x - z)) :=
      (idna_spatialDensityDeriv_continuous hf ht).comp (continuous_const.sub continuous_id)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
      (F := FN) (F' := FN') (bound := fun z => MD * ‖rkNear α z‖)
      (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      have hc : Continuous (fun z : Pos => ρ (x' - z)) :=
        hρcont.comp (continuous_const.sub continuous_id)
      have hs : AEStronglyMeasurable (fun z : Pos => ρ (x' - z)) (volume : Measure Pos) :=
        hc.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear α z) (volume : Measure Pos) :=
        (measurable_rkNear α).aestronglyMeasurable
      exact hs.smul hv
    · exact hnear_int x
    · exact (aux0.comp_aestronglyMeasurable
        (hDcont.aestronglyMeasurable.prodMk (measurable_rkNear α).aestronglyMeasurable))
    · refine Filter.Eventually.of_forall fun z x' _ => ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have hz : ‖rkNear α z‖ ≤ ‖rkNear α z‖ := le_rfl
      exact mul_le_mul_of_nonneg_right (hMD t ht (x' - z)) (norm_nonneg _)
    · exact (integrable_rkNear hα.lt_three).norm.const_mul MD
    · refine Filter.Eventually.of_forall fun z x' _ => ?_
      have hsub : HasFDerivAt (fun x' : Pos => x' - z) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const z
      have hcomp := (idna_spatialDensity_hasFDerivAt hf ht (x' - z)).comp x' hsub
      have hc : HasFDerivAt (fun x' : Pos => ρ (x' - z))
          (spatialDensityDeriv f t (x' - z)) x' := by
        simpa [ρ, ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
      have hcs := hc.smul_const (rkNear α z)
      simpa [FN', ρ] using hcs
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  let FF : Pos → Pos → Pos := fun x' y => ρ y • rkFar α (x' - y)
  let FF' : Pos → Pos → Pos →L[ℝ] Pos := fun x' y =>
    ρ y • fderiv ℝ (rkFar α) (x' - y)
  have hfar_int : Integrable (FF x) (volume : Measure Pos) := by
    obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
    have hboundF : Integrable (fun y : Pos => ‖ρ y‖ * B) (volume : Measure Pos) :=
      hρint.norm.mul_const B
    refine hboundF.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (x - y)) (volume : Measure Pos) :=
        ((measurable_rkFar α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [show FF x y = ρ y • rkFar α (x - y) from rfl, norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
  have hfar_deriv : HasFDerivAt Efar
      (∫ y : Pos, ρ y • fderiv ℝ (rkFar α) (x - y)) x := by
    have hKd : Continuous (fun y : Pos => fderiv ℝ (rkFar α) (x - y)) :=
      (continuous_fderiv_rkFar hα.one_lt).comp (continuous_const.sub continuous_id)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
      (F := FF) (F' := FF') (bound := fun y => ‖ρ y‖ * Mfar)
      (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      have hc : Continuous (fun y : Pos => rkFar α (x' - y)) :=
        (contDiff_rkFar hα.one_lt).continuous.comp (continuous_const.sub continuous_id)
      have hs : AEStronglyMeasurable (fun y : Pos => ρ y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (x' - y)) (volume : Measure Pos) :=
        hc.aestronglyMeasurable
      exact hs.smul hv
    · exact hfar_int
    · have hs : AEStronglyMeasurable (fun y : Pos => ρ y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => fderiv ℝ (rkFar α) (x - y))
          (volume : Measure Pos) := hKd.aestronglyMeasurable
      exact hs.smul hv
    · refine Filter.Eventually.of_forall fun y x' _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMfar (x' - y)) (abs_nonneg (ρ y))
    · exact hρint.norm.mul_const Mfar
    · refine Filter.Eventually.of_forall fun y x' _ => ?_
      have hd : DifferentiableAt ℝ (rkFar α) (x' - y) :=
        ((contDiff_rkFar hα.one_lt).differentiable (by simp)) (x' - y)
      have hsub : HasFDerivAt (fun x' : Pos => x' - y) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const y
      have hcomp := hd.hasFDerivAt.comp x' hsub
      have hc : HasFDerivAt (fun x' : Pos => rkFar α (x' - y))
          (fderiv ℝ (rkFar α) (x' - y)) x' := by
        simpa [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
      have hcs := hc.const_smul (ρ y)
      have hcs' : HasFDerivAt (fun x'' : Pos => ρ y • rkFar α (x'' - y))
          (ρ y • fderiv ℝ (rkFar α) (x' - y)) x' := by
        have hfun : (fun x'' : Pos => ρ y • rkFar α (x'' - y)) =
            ρ y • (fun x'' : Pos => rkFar α (x'' - y)) := by
          funext x''; simp
        rw [hfun]
        exact hcs
      simpa [FF, FF'] using hcs' 
  have hsum := hnear_deriv.add hfar_deriv
  have hsum' : HasFDerivAt (fun x' : Pos => Enear x' + Efar x')
      ((∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)) +
        (∫ y : Pos, ρ y • fderiv ℝ (rkFar α) (x - y))) x := by
    have hfun : (fun x' : Pos => Enear x' + Efar x') =
        (fun x' : Pos => Enear x') + (fun x' : Pos => Efar x') := by
      funext x'; simp
    rw [hfun]
    exact hsum
  rw [hEq]
  simpa [rieszFieldDeriv, Enear, Efar, ρ] using hsum' 




end RieszChaos.FlatM4
