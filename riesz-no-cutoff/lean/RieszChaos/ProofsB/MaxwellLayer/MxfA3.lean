module

public import RieszChaos.ProofsB.MaxwellLayer.MxfA2

/-! # Riesz field of a signed density, part 3: continuity and the derivative bound (copy of `TwoLaw.RieszFlowPotential`) -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

lemma mxf_rieszField_continuousOn_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : MxfPath α T f) :
    ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  let s : Set (ℝ × Pos) := profileTimeInterval T ×ˢ (univ : Set Pos)
  obtain ⟨R, hR0, hR⟩ := mxf_exists_spatialDensity_bound_gen hf
  have hnear_cont : ContinuousOn
      (fun p : ℝ × Pos => ∫ z : Pos, spatialDensity f p.1 (p.2 - z) • rkNear α z) s := by
    have hbound : Integrable (fun z : Pos => R * ‖rkNear α z‖) (volume : Measure Pos) :=
      (integrable_rkNear hα.lt_three).norm.const_mul R
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos) (s := s)
      (F := fun p z => spatialDensity f p.1 (p.2 - z) • rkNear α z)
      (bound := fun z => R * ‖rkNear α z‖) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hs : AEStronglyMeasurable (fun z : Pos => spatialDensity f p.1 (p.2 - z))
          (volume : Measure Pos) :=
        ((mxf_spatialDensity_continuous_gen hf hp.1).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear α z) (volume : Measure Pos) :=
        (measurable_rkNear α).aestronglyMeasurable
      exact hs.smul hv
    · intro p hp
      filter_upwards with z
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR p.1 hp.1 (p.2 - z)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hbase := mxf_spatialDensity_continuousOn_gen (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, p.2 - z)) s :=
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 (p.2 - z)) s := by
        have hcomp := ContinuousOn.comp (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, p.2 - z)) (t := profileTimeInterval T ×ˢ (univ : Set Pos))
          (s := s) hbase hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      exact hρ.smul continuousOn_const
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := mxf_exists_spatialMajorant_gen hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
  have hfar_cont : ContinuousOn
      (fun p : ℝ × Pos => ∫ y : Pos, spatialDensity f p.1 y • rkFar α (p.2 - y)) s := by
    have hbound : Integrable (fun y : Pos => W y * B) (volume : Measure Pos) :=
      hWint.mul_const B
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos) (s := s)
      (F := fun p y => spatialDensity f p.1 y • rkFar α (p.2 - y))
      (bound := fun y => W y * B) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f p.1 y)
          (volume : Measure Pos) :=
        (mxf_spatialDensity_continuous_gen hf hp.1).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (p.2 - y))
          (volume : Measure Pos) :=
        (((contDiff_rkFar hα.one_lt).continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
      exact hs.smul hv
    · intro p hp
      filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have hWy : 0 ≤ W y := (abs_nonneg _).trans (hWbound p.1 hp.1 y)
      exact mul_le_mul (hWbound p.1 hp.1 y) (hB (p.2 - y)) (norm_nonneg _) hWy
    · refine Filter.Eventually.of_forall fun y => ?_
      have hbase := mxf_spatialDensity_continuousOn_gen (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, y)) s :=
        (continuous_fst.prodMk continuous_const).continuousOn
      have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y) s := by
        have hcomp := ContinuousOn.comp (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, y)) (t := profileTimeInterval T ×ˢ (univ : Set Pos))
          (s := s) hbase hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      have hk : ContinuousOn (fun p : ℝ × Pos => rkFar α (p.2 - y)) s :=
        (((contDiff_rkFar hα.one_lt).continuous.comp
          (continuous_snd.sub continuous_const))).continuousOn
      exact hρ.smul hk
  have hsum : ContinuousOn
      (fun p : ℝ × Pos =>
        (∫ z : Pos, spatialDensity f p.1 (p.2 - z) • rkNear α z) +
        (∫ y : Pos, spatialDensity f p.1 y • rkFar α (p.2 - y))) s :=
    hnear_cont.add hfar_cont
  refine hsum.congr ?_
  intro p hp
  exact mxf_rieszField_eq_near_add_far_gen hα hf hp.1 p.2

lemma mxf_rieszFieldDeriv_continuousOn_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : MxfPath α T f) :
    ContinuousOn (fun p : ℝ × Pos => rieszFieldDeriv α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  let s : Set (ℝ × Pos) := profileTimeInterval T ×ˢ (univ : Set Pos)
  obtain ⟨MD, hMD0, hMD⟩ := mxf_exists_spatialDensityDeriv_bound_gen hf
  have aux0 : Continuous fun q : (Pos →L[ℝ] ℝ) × Pos => q.1.smulRight q.2 :=
    (StrongDual.smulRightL ℝ Pos Pos).continuous₂
  have hnear_cont : ContinuousOn
      (fun p : ℝ × Pos =>
        ∫ z : Pos, (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear α z)) s := by
    have hbound : Integrable (fun z : Pos => MD * ‖rkNear α z‖) (volume : Measure Pos) :=
      (integrable_rkNear hα.lt_three).norm.const_mul MD
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] Pos) (s := s)
      (F := fun p z => (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear α z))
      (bound := fun z => MD * ‖rkNear α z‖) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hDc : Continuous (fun z : Pos => spatialDensityDeriv f p.1 (p.2 - z)) :=
        (mxf_spatialDensityDeriv_continuous_gen hf hp.1).comp (continuous_const.sub continuous_id)
      exact aux0.comp_aestronglyMeasurable
        (hDc.aestronglyMeasurable.prodMk (measurable_rkNear α).aestronglyMeasurable)
    · intro p hp
      filter_upwards with z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hMD p.1 hp.1 (p.2 - z)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hbase := mxf_spatialDensityDeriv_continuousOn_gen (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, p.2 - z)) s :=
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      have hD : ContinuousOn (fun p : ℝ × Pos => spatialDensityDeriv f p.1 (p.2 - z)) s := by
        have hcomp := ContinuousOn.comp
          (g := fun q : ℝ × Pos => spatialDensityDeriv f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, p.2 - z))
          (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := s) hbase hmap
          (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      have hsmulR : Continuous fun q : Pos →L[ℝ] ℝ => q.smulRight (rkNear α z) :=
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos).flip (rkNear α z)).continuous
      exact hsmulR.comp_continuousOn hD
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := mxf_exists_spatialMajorant_gen hf
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  have hfar_cont : ContinuousOn
      (fun p : ℝ × Pos =>
        ∫ y : Pos, spatialDensity f p.1 y • fderiv ℝ (rkFar α) (p.2 - y)) s := by
    have hbound : Integrable (fun y : Pos => W y * Mfar) (volume : Measure Pos) :=
      hWint.mul_const Mfar
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] Pos) (s := s)
      (F := fun p y => spatialDensity f p.1 y • fderiv ℝ (rkFar α) (p.2 - y))
      (bound := fun y => W y * Mfar) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f p.1 y)
          (volume : Measure Pos) :=
        (mxf_spatialDensity_continuous_gen hf hp.1).aestronglyMeasurable
      have hv : AEStronglyMeasurable
          (fun y : Pos => fderiv ℝ (rkFar α) (p.2 - y)) (volume : Measure Pos) :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact hs.smul hv
    · intro p hp
      filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have hWy : 0 ≤ W y := (abs_nonneg _).trans (hWbound p.1 hp.1 y)
      exact mul_le_mul (hWbound p.1 hp.1 y) (hMfar (p.2 - y)) (norm_nonneg _) hWy
    · refine Filter.Eventually.of_forall fun y => ?_
      have hbase := mxf_spatialDensity_continuousOn_gen (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, y)) s :=
        (continuous_fst.prodMk continuous_const).continuousOn
      have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y) s := by
        have hcomp := ContinuousOn.comp (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, y)) (t := profileTimeInterval T ×ˢ (univ : Set Pos))
          (s := s) hbase hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      have hk : ContinuousOn
          (fun p : ℝ × Pos => fderiv ℝ (rkFar α) (p.2 - y)) s :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_snd.sub continuous_const)).continuousOn
      exact hρ.smul hk
  have hsum : ContinuousOn
      (fun p : ℝ × Pos =>
        (∫ z : Pos, (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear α z)) +
        (∫ y : Pos, spatialDensity f p.1 y • fderiv ℝ (rkFar α) (p.2 - y))) s :=
    hnear_cont.add hfar_cont
  refine hsum.congr ?_
  intro p hp
  rfl

lemma mxf_exists_rieszFieldDeriv_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : MxfPath α T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszFieldDeriv α f t x‖ ≤ K := by
  obtain ⟨MD, hMD0, hMD⟩ := mxf_exists_spatialDensityDeriv_bound_gen hf
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := mxf_exists_spatialMajorant_gen hf
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  have hKn_int : Integrable (fun z : Pos => MD * ‖rkNear α z‖) (volume : Measure Pos) :=
    (integrable_rkNear hα.lt_three).norm.const_mul MD
  have hKf_int : Integrable (fun y : Pos => Mfar * W y) (volume : Measure Pos) :=
    hWint.const_mul Mfar
  set Kn : ℝ := ∫ z : Pos, MD * ‖rkNear α z‖ with hKn
  set Kf : ℝ := ∫ y : Pos, Mfar * W y with hKf
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hWnonneg : ∀ y : Pos, 0 ≤ W y := fun y => (abs_nonneg _).trans (hWbound 0 h0 y)
  have hKn0 : 0 ≤ Kn := integral_nonneg fun z => mul_nonneg hMD0 (norm_nonneg _)
  have hKf0 : 0 ≤ Kf := integral_nonneg fun y => mul_nonneg hMfar0 (hWnonneg y)
  refine ⟨Kn + Kf, add_nonneg hKn0 hKf0, ?_⟩
  intro t ht x
  have hnear_int : Integrable
      (fun z : Pos => (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z))
      (volume : Measure Pos) := by
    have hb := (integrable_rkNear hα.lt_three).norm.const_mul MD
    refine hb.mono' ?_ ?_
    · have hDc : Continuous (fun z : Pos => spatialDensityDeriv f t (x - z)) :=
        (mxf_spatialDensityDeriv_continuous_gen hf ht).comp (continuous_const.sub continuous_id)
      have haux : Continuous fun q : (Pos →L[ℝ] ℝ) × Pos => q.1.smulRight q.2 :=
        (StrongDual.smulRightL ℝ Pos Pos).continuous₂
      exact haux.comp_aestronglyMeasurable
        (hDc.aestronglyMeasurable.prodMk (measurable_rkNear α).aestronglyMeasurable)
    · filter_upwards with z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hMD t ht (x - z)) (norm_nonneg _)
  have hfar_int : Integrable
      (fun y : Pos => spatialDensity f t y • fderiv ℝ (rkFar α) (x - y))
      (volume : Measure Pos) := by
    have hb : Integrable (fun y : Pos => Mfar * W y) (volume : Measure Pos) :=
      hWint.const_mul Mfar
    refine hb.mono' ?_ ?_
    · have hρ : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        (mxf_spatialDensity_continuous_gen hf ht).aestronglyMeasurable
      have hk : AEStronglyMeasurable (fun y : Pos => fderiv ℝ (rkFar α) (x - y))
          (volume : Measure Pos) :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact hρ.smul hk
    · filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |spatialDensity f t y| ≤ W y := hWbound t ht y
      have h2 : ‖fderiv ℝ (rkFar α) (x - y)‖ ≤ Mfar := hMfar (x - y)
      calc |spatialDensity f t y| * ‖fderiv ℝ (rkFar α) (x - y)‖
          ≤ W y * Mfar := mul_le_mul h1 h2 (norm_nonneg _) (hWnonneg y)
        _ = Mfar * W y := mul_comm _ _
  have hnear_le : ‖∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)‖ ≤ Kn := by
    calc _ ≤ ∫ z : Pos, ‖(spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Pos, MD * ‖rkNear α z‖ := by
          refine integral_mono hnear_int.norm hKn_int ?_
          intro z
          change ‖(spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)‖ ≤ MD * ‖rkNear α z‖
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_right (hMD t ht (x - z)) (norm_nonneg _)
      _ = Kn := rfl
  have hfar_le : ‖∫ y : Pos, spatialDensity f t y • fderiv ℝ (rkFar α) (x - y)‖ ≤ Kf := by
    calc _ ≤ ∫ y : Pos, ‖spatialDensity f t y • fderiv ℝ (rkFar α) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos, Mfar * W y := by
          refine integral_mono hfar_int.norm hKf_int ?_
          intro y
          change ‖spatialDensity f t y • fderiv ℝ (rkFar α) (x - y)‖ ≤ Mfar * W y
          rw [norm_smul, Real.norm_eq_abs]
          have h1 : |spatialDensity f t y| ≤ W y := hWbound t ht y
          have h2 : ‖fderiv ℝ (rkFar α) (x - y)‖ ≤ Mfar := hMfar (x - y)
          calc |spatialDensity f t y| * ‖fderiv ℝ (rkFar α) (x - y)‖
              ≤ W y * Mfar := mul_le_mul h1 h2 (norm_nonneg _) (hWnonneg y)
            _ = Mfar * W y := mul_comm _ _
      _ = Kf := rfl
  refine (norm_add_le _ _).trans ?_
  simpa [rieszFieldDeriv] using add_le_add hnear_le hfar_le


end RieszChaos.ProofsB.Mxw
