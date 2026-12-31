module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M6Smooth1

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos

namespace RieszChaos.ProofsB.S11Migrate.M7.M6Smooth

noncomputable def spatialDensityDeriv (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :
    Pos →L[ℝ] ℝ :=
  ∫ v : Pos, (fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)

lemma spatialDensity_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    HasFDerivAt (fun x' : Pos => spatialDensity f t x') (spatialDensityDeriv f t x) x := by
  obtain ⟨C, hC, hbound⟩ := schwartz_fderiv_bound hf
  let F : Pos → Pos → ℝ := fun x' v => f t (x', v)
  let F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x' v =>
    (fderiv ℝ (f t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)
  let bound : Pos → ℝ := fun v => C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)).const_mul C
  have hderiv_cont : Continuous (fun z : Phase => fderiv ℝ (f t) z) :=
    (hf.schwartz.contDiff t ht).continuous_fderiv (by simp)
  have hF'_cont : Continuous (fun v : Pos => F' x v) := by
    have h1 : Continuous (fun v : Pos => fderiv ℝ (f t) (x, v)) :=
      hderiv_cont.comp (continuous_const.prodMk continuous_id)
    exact h1.clm_comp continuous_const
  have hF'_bound : ∀ x' v : Pos, ‖F' x' v‖ ≤ bound v := by
    intro x' v
    have h1 : ‖(fderiv ℝ (f t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
        ‖fderiv ℝ (f t) (x', v)‖ := by
      calc ‖(fderiv ℝ (f t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
          ≤ ‖fderiv ℝ (f t) (x', v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f t) (x', v)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (f t) (x', v)‖ := mul_one _
    have h2 := hbound t ht (x', v)
    have h3 := one_add_phaseNormSq_rpow_neg_le_velocity x' v (p := 5)
    calc ‖F' x' v‖ ≤ ‖fderiv ℝ (f t) (x', v)‖ := h1
      _ ≤ C * (1 + phaseNormSq ((x', v) : Phase)) ^ (-5 : ℝ) := h2
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left h3 hC
  have hD : HasFDerivAt (fun x' : Pos => ∫ v : Pos, F x' v)
      (∫ v : Pos, F' x v) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := ℝ) (H := Pos) (α := Pos)
      (F := F) (F' := F') (bound := bound) (s := (univ : Set Pos))
      (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ hbound_int ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      exact (((hf.schwartz.contDiff t ht).continuous.comp
        ((continuous_const (y := x')).prodMk continuous_id))).aestronglyMeasurable
    · exact hf.classical.spatialDensity_integrable t ht x
    · exact hF'_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      simpa [bound] using hF'_bound x' v
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      have hd : Differentiable ℝ (f t) :=
        (hf.schwartz.contDiff t ht).differentiable (by norm_num)
      have hcomp := (hd (x', v)).hasFDerivAt.comp x' (hasFDerivAt_prodMk_left x' v)
      simpa [F, F', Function.comp_def] using hcomp
  simpa [spatialDensity, spatialDensityDeriv, F, F'] using hD

lemma spatialDensityDeriv_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensityDeriv f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨C, hC, hbound⟩ := schwartz_fderiv_bound hf
  let F : (ℝ × Pos) → Pos → (Pos →L[ℝ] ℝ) := fun p v =>
    (fderiv ℝ (f p.1) (p.2, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)
  let bound : Pos → ℝ := fun v => C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)).const_mul C
  have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] ℝ)
    (s := profileTimeInterval T ×ˢ (Set.univ : Set Pos))
    (F := F) (bound := bound) ?_ ?_ hbound_int ?_
  · simpa [spatialDensityDeriv, F] using h
  · intro p hp
    have h1 : Continuous (fun v : Pos => fderiv ℝ (f p.1) (p.2, v)) :=
      ((hf.schwartz.contDiff p.1 hp.1).continuous_fderiv (by simp)).comp
        (continuous_const.prodMk continuous_id)
    exact (h1.clm_comp continuous_const).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun v => ?_
    have h1 : ‖(fderiv ℝ (f p.1) (p.2, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ ‖fderiv ℝ (f p.1) (p.2, v)‖ := by
      calc ‖(fderiv ℝ (f p.1) (p.2, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
          ≤ ‖fderiv ℝ (f p.1) (p.2, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f p.1) (p.2, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (f p.1) (p.2, v)‖ := mul_one _
    have h2 := hbound p.1 hp.1 (p.2, v)
    have h3 := one_add_phaseNormSq_rpow_neg_le_velocity p.2 v (p := 5)
    calc ‖F p v‖ ≤ ‖fderiv ℝ (f p.1) (p.2, v)‖ := h1
      _ ≤ C * (1 + phaseNormSq ((p.2, v) : Phase)) ^ (-5 : ℝ) := h2
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left h3 hC
  · refine Filter.Eventually.of_forall fun v => ?_
    have hslice := continuousOn_fderiv_slice hf.classical hf.hT
    have hmap' : ContinuousOn (fun p : ℝ × Pos => (p.1, (p.2, v)))
        (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
      exact (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
    have hcomp : ContinuousOn
        (fun p : ℝ × Pos => fderiv ℝ (f p.1) (p.2, v))
        (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) :=
      hslice.comp hmap' (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact hcomp.clm_comp continuousOn_const

lemma spatialDensityDeriv_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun x : Pos => spatialDensityDeriv f t x) := by
  have hcont := spatialDensityDeriv_continuousOn (f := f) hf
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensityDeriv f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma exists_spatialDensityDeriv_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcSmooth α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖spatialDensityDeriv f t x‖ ≤ M := by
  obtain ⟨C, hC, hbound⟩ := schwartz_fderiv_bound hf
  have h5 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-5 : ℝ))
      (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)
  set I5 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) with hI5
  have hI5_nonneg : 0 ≤ I5 := integral_nonneg fun v => by positivity
  refine ⟨C * I5, mul_nonneg hC hI5_nonneg, ?_⟩
  intro t ht x
  have hint : Integrable (fun v : Pos =>
      (fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos))
      (volume : Measure Pos) := by
    refine ((h5.const_mul C).mono' ?_ ?_)
    · have hderiv_cont : Continuous (fun z : Phase => fderiv ℝ (f t) z) :=
        (hf.schwartz.contDiff t ht).continuous_fderiv (by simp)
      exact ((hderiv_cont.comp (continuous_const.prodMk continuous_id)).clm_comp
        continuous_const).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      have h1 : ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
          ‖fderiv ℝ (f t) (x, v)‖ := by
        calc ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
            ≤ ‖fderiv ℝ (f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * 1 :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
                (norm_nonneg _)
          _ = ‖fderiv ℝ (f t) (x, v)‖ := mul_one _
      have h2 := hbound t ht (x, v)
      have h3 := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 5)
      calc _ ≤ ‖fderiv ℝ (f t) (x, v)‖ := h1
        _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) := h2
        _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left h3 hC
  have hmain : ‖spatialDensityDeriv f t x‖ ≤
      ∫ v : Pos, C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := by
    unfold spatialDensityDeriv
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hint.norm (h5.const_mul C) ?_
    intro v
    have h1 : ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
        ‖fderiv ℝ (f t) (x, v)‖ := by
      calc ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
          ≤ ‖fderiv ℝ (f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (f t) (x, v)‖ := mul_one _
    have h2 := hbound t ht (x, v)
    have h3 := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 5)
    calc _ ≤ ‖fderiv ℝ (f t) (x, v)‖ := h1
      _ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-5 : ℝ) := h2
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ) := mul_le_mul_of_nonneg_left h3 hC
  refine hmain.trans_eq ?_
  rw [integral_const_mul, hI5]



/-! ## The Riesz kernel decomposition and its regularity -/


end RieszChaos.ProofsB.S11Migrate.M7.M6Smooth
