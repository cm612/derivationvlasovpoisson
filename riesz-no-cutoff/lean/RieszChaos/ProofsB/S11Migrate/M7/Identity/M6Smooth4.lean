module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6Smooth3

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos
open RieszChaos.FlatM4

namespace RieszChaos.ProofsB.S11Migrate.M7.M6Smooth

noncomputable def rieszFieldDeriv (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :
    Pos →L[ℝ] Pos :=
  (∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear α z)) +
  (∫ y : Pos, spatialDensity f t y • fderiv ℝ (rkFar α) (x - y))

lemma rieszField_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcSmooth α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    HasFDerivAt (fun x' : Pos => rieszField α f t x') (rieszFieldDeriv α f t x) x := by
  let ρ : Pos → ℝ := spatialDensity f t
  let Enear : Pos → Pos := fun x' => ∫ z : Pos, ρ (x' - z) • rkNear α z
  let Efar : Pos → Pos := fun x' => ∫ y : Pos, ρ y • rkFar α (x' - y)
  have hEq : rieszField α f t = fun x' => Enear x' + Efar x' := by
    funext x'
    exact rieszField_eq_near_add_far hα hf ht x'
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound hf
  obtain ⟨MD, hMD0, hMD⟩ := exists_spatialDensityDeriv_bound hf
  have hρcont : Continuous ρ := spatialDensity_continuous hf ht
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
      (spatialDensityDeriv_continuous hf ht).comp (continuous_const.sub continuous_id)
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
      have hcomp := (spatialDensity_hasFDerivAt hf ht (x' - z)).comp x' hsub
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



lemma rieszField_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcSmooth α T f) :
    ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  let s : Set (ℝ × Pos) := profileTimeInterval T ×ˢ (univ : Set Pos)
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound hf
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
        ((spatialDensity_continuous hf hp.1).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear α z) (volume : Measure Pos) :=
        (measurable_rkNear α).aestronglyMeasurable
      exact hs.smul hv
    · intro p hp
      filter_upwards with z
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR p.1 hp.1 (p.2 - z)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hbase := spatialDensity_continuousOn (f := f) hf
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, p.2 - z)) s :=
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 (p.2 - z)) s := by
        have hcomp := ContinuousOn.comp (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, p.2 - z)) (t := profileTimeInterval T ×ˢ (univ : Set Pos))
          (s := s) hbase hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      exact hρ.smul continuousOn_const
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := exists_spatialMajorant hf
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
        (spatialDensity_continuous hf hp.1).aestronglyMeasurable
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
      have hbase := spatialDensity_continuousOn (f := f) hf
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
  exact rieszField_eq_near_add_far hα hf hp.1 p.2

lemma rieszFieldDeriv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcSmooth α T f) :
    ContinuousOn (fun p : ℝ × Pos => rieszFieldDeriv α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  let s : Set (ℝ × Pos) := profileTimeInterval T ×ˢ (univ : Set Pos)
  obtain ⟨MD, hMD0, hMD⟩ := exists_spatialDensityDeriv_bound hf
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
        (spatialDensityDeriv_continuous hf hp.1).comp (continuous_const.sub continuous_id)
      exact aux0.comp_aestronglyMeasurable
        (hDc.aestronglyMeasurable.prodMk (measurable_rkNear α).aestronglyMeasurable)
    · intro p hp
      filter_upwards with z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hMD p.1 hp.1 (p.2 - z)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hbase := spatialDensityDeriv_continuousOn (f := f) hf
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
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := exists_spatialMajorant hf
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
        (spatialDensity_continuous hf hp.1).aestronglyMeasurable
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
      have hbase := spatialDensity_continuousOn (f := f) hf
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

lemma exists_rieszFieldDeriv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcSmooth α T f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszFieldDeriv α f t x‖ ≤ K := by
  obtain ⟨MD, hMD0, hMD⟩ := exists_spatialDensityDeriv_bound hf
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := exists_spatialMajorant hf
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
        (spatialDensityDeriv_continuous hf ht).comp (continuous_const.sub continuous_id)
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
        (spatialDensity_continuous hf ht).aestronglyMeasurable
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



end RieszChaos.ProofsB.S11Migrate.M7.M6Smooth
