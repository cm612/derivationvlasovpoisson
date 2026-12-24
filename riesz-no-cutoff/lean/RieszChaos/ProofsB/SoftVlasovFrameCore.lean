module

public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.IndependentFlowSupport
public import RieszChaos.Proofs.Centring
public import RieszChaos.Setting.Linearised
public import CoulombCutoff.Infra.Flow.TimeDependent
public import CoulombCutoff.Infra.VP.LocalFlow
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# Exact soft Vlasov frame on `[0,T0]` (proof of `exists_softVlasovFrame`)

We construct the characteristic flow of the exact Coulomb field of a
`SoftProfileCoulomb T0 f` on the interval `[0,T0]`, and prove the fields of
`IsSoftVlasovFrameOn T0 f`.  The field is extended to all real times by the
clamp `softTimeClamp T0`; on `[0,T0]` the clamp is the identity.  The
regularity of the field in the spatial variable is obtained from the
`SoftRegularity` rapid-decay package (derivative orders `0,1`) with the same
near/far decomposition of the Riesz kernel as in `ProofsB/RieszFlowPotential`.

The file imports only definitions, never the statement file
`RieszChaos.Soft.ExactCoulomb` (the latter has no separate definitions
module yet).  The wrapper `exists_softVlasovFrame` for the frozen structure
`IsSoftVlasovFrameOn` is in `SoftVlasovFrame.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.ProofsB

/-! ## Spatial derivative of the Soft regularised density -/

lemma soft_schwartz_fderiv_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * (1 + phaseNormSq z) ^ (-5 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := hreg.rapid_decay 1 (by norm_num) 10
  refine ⟨C, hC, ?_⟩
  intro t ht z
  have h := hbound t ht z
  rw [norm_iteratedFDeriv_one] at h
  have hbr : japaneseBracket z ^ (10 : ℕ) = (1 + phaseNormSq z) ^ (5 : ℕ) := by
    have h2 : japaneseBracket z ^ 2 = 1 + phaseNormSq z := japaneseBracket_sq z
    calc japaneseBracket z ^ (10 : ℕ) = (japaneseBracket z ^ 2) ^ (5 : ℕ) := by ring
      _ = (1 + phaseNormSq z) ^ (5 : ℕ) := by rw [h2]
  have hpos : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have h5 : 0 < (1 + phaseNormSq z) ^ (5 : ℕ) := by positivity
  have hle : (1 + phaseNormSq z) ^ (5 : ℕ) * ‖fderiv ℝ (f t) z‖ ≤ C := by
    rwa [hbr] at h
  have hup : ‖fderiv ℝ (f t) z‖ ≤ C / ((1 + phaseNormSq z) ^ (5 : ℕ)) := by
    rw [le_div_iff₀ h5]
    simpa [mul_comm] using hle
  have hinv : C / ((1 + phaseNormSq z) ^ (5 : ℕ)) =
      C * (1 + phaseNormSq z) ^ (-5 : ℝ) := by
    rw [div_eq_mul_inv]
    congr 1
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast]
  exact hup.trans_eq hinv

lemma soft_fderiv_slice_eq_fderivWithin {T0 : ℝ} {K : Pos → Pos} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVlasovWithKernelOnInterval K T0 f) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) (z : Phase) :
    fderiv ℝ (f t) z =
      (fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase) := by
  let S : Set (ℝ × Phase) := softTimeInterval T0 ×ˢ (Set.univ : Set Phase)
  have hdiff : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => f p.1 p.2) S (t, z) :=
    (hf.contDiffOn.contDiffWithinAt (by exact ⟨ht, mem_univ z⟩)).differentiableWithinAt
      one_ne_zero
  have hF : HasFDerivWithinAt (fun p : ℝ × Phase => f p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) S (t, z)) S (t, z) :=
    hdiff.hasFDerivWithinAt
  have hg : HasFDerivAt (fun z' : Phase => (t, z'))
      (ContinuousLinearMap.inr ℝ ℝ Phase) z :=
    hasFDerivAt_prodMk_right t z
  have hcomp := hF.comp_hasFDerivAt z hg
    (Filter.Eventually.of_forall fun z' => by
      exact ⟨ht, mem_univ z'⟩)
  have hfun : ((fun p : ℝ × Phase => f p.1 p.2) ∘ (fun z' : Phase => (t, z'))) = f t := rfl
  rw [hfun] at hcomp
  exact hcomp.fderiv

lemma soft_continuousOn_fderiv_slice {T0 : ℝ} {K : Pos → Pos} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVlasovWithKernelOnInterval K T0 f) (hT0 : 0 < T0) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
  let S : Set (ℝ × Phase) := softTimeInterval T0 ×ˢ (Set.univ : Set Phase)
  have hS : UniqueDiffOn ℝ S := by
    dsimp [S]
    exact UniqueDiffOn.prod (uniqueDiffOn_Icc hT0) uniqueDiffOn_univ
  have hcontL : ContinuousOn
      (fun p : ℝ × Phase =>
        fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) S p) S :=
    hf.contDiffOn.continuousOn_fderivWithin hS (by simp)
  have hcomp : ContinuousOn
      (fun p : ℝ × Phase =>
        (fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) S p).comp
          (ContinuousLinearMap.inr ℝ ℝ Phase)) S :=
    hcontL.clm_comp continuousOn_const
  refine hcomp.congr ?_
  intro p hp
  exact soft_fderiv_slice_eq_fderivWithin hf hp.1 p.2

lemma soft_spatialDensity_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : Pos) :
    HasFDerivAt (fun x' : Pos => spatialDensity f t x') (spatialDensityDeriv f t x) x := by
  obtain ⟨C, hC, hbound⟩ := soft_schwartz_fderiv_bound hf.regularity
  let F : Pos → Pos → ℝ := fun x' v => f t (x', v)
  let F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x' v =>
    (fderiv ℝ (f t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)
  let bound : Pos → ℝ := fun v => C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)).const_mul C
  have hderiv_cont : Continuous (fun z : Phase => fderiv ℝ (f t) z) :=
    (hf.regularity.slice_contDiff t ht).continuous_fderiv (by simp)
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
      exact (((hf.regularity.slice_contDiff t ht).continuous.comp
        ((continuous_const (y := x')).prodMk continuous_id))).aestronglyMeasurable
    · exact hf.classical.spatialDensity_integrable t ht x
    · exact hF'_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      simpa [bound] using hF'_bound x' v
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      have hd : Differentiable ℝ (f t) :=
        (hf.regularity.slice_contDiff t ht).differentiable (by simp)
      have hcomp := (hd (x', v)).hasFDerivAt.comp x' (hasFDerivAt_prodMk_left x' v)
      simpa [F, F', Function.comp_def] using hcomp
  simpa [spatialDensity, spatialDensityDeriv, F, F'] using hD

lemma soft_spatialDensityDeriv_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensityDeriv f p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) := by
  obtain ⟨C, hC, hbound⟩ := soft_schwartz_fderiv_bound hf.regularity
  let F : (ℝ × Pos) → Pos → (Pos →L[ℝ] ℝ) := fun p v =>
    (fderiv ℝ (f p.1) (p.2, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)
  let bound : Pos → ℝ := fun v => C * (1 + ‖v‖ ^ 2) ^ (-5 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 5) (by norm_num)).const_mul C
  have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] ℝ)
    (s := softTimeInterval T0 ×ˢ (Set.univ : Set Pos))
    (F := F) (bound := bound) ?_ ?_ hbound_int ?_
  · simpa [spatialDensityDeriv, F] using h
  · intro p hp
    have h1 : Continuous (fun v : Pos => fderiv ℝ (f p.1) (p.2, v)) :=
      ((hf.regularity.slice_contDiff p.1 hp.1).continuous_fderiv (by simp)).comp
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
    have hslice := soft_continuousOn_fderiv_slice hf.classical hT0
    have hmap' : ContinuousOn (fun p : ℝ × Pos => (p.1, (p.2, v)))
        (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) := by
      exact (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
    have hcomp : ContinuousOn
        (fun p : ℝ × Pos => fderiv ℝ (f p.1) (p.2, v))
        (softTimeInterval T0 ×ˢ (Set.univ : Set Pos)) :=
      hslice.comp hmap' (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact hcomp.clm_comp continuousOn_const

lemma soft_spatialDensityDeriv_continuous {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun x : Pos => spatialDensityDeriv f t x) := by
  have hcont := soft_spatialDensityDeriv_continuousOn hf hT0
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensityDeriv f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma soft_exists_spatialDensityDeriv_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖spatialDensityDeriv f t x‖ ≤ M := by
  obtain ⟨C, hC, hbound⟩ := soft_schwartz_fderiv_bound hf.regularity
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
        (hf.regularity.slice_contDiff t ht).continuous_fderiv (by simp)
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

/-! ## Pointwise continuity, bounds and majorants for the Soft density -/

lemma soft_spatialDensity_continuous {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun x : Pos => spatialDensity f t x) := by
  have hcont := soft_spatialDensity_continuousOn hf.regularity
  have hmap : Continuous (fun x : Pos => (t, x)) := continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensity f p.1 p.2) ∘ (fun x : Pos => (t, x)))
      (univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma soft_exists_spatialDensity_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      |spatialDensity f t x| ≤ R := by
  obtain ⟨C, hC, hbound⟩ := soft_spatialDensity_bound hf.regularity
  refine ⟨C, hC, ?_⟩
  intro t ht x
  have h := hbound t ht x
  have hle : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have hr := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
    simpa using hr
  exact h.trans (mul_le_of_le_one_right hC hle)

lemma soft_exists_spatialMajorant {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (_hT0 : 0 < T0) :
    ∃ (W : Pos → ℝ) (C : ℝ), 0 ≤ C ∧ Integrable W ∧
      (∀ t ∈ softTimeInterval T0, ∀ x : Pos, |spatialDensity f t x| ≤ W x) ∧
      (∀ t ∈ softTimeInterval T0, Integrable (spatialDensity f t)) := by
  obtain ⟨C, hC, hbound⟩ := soft_spatialDensity_bound hf.regularity
  let W : Pos → ℝ := fun x => C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)
  have hWint : Integrable W :=
    (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul C
  refine ⟨W, C, hC, hWint, fun t ht x => hbound t ht x, ?_⟩
  intro t ht
  exact (hf.classical.integrable t ht).integral_prod_left

/-! ## Near/far decomposition and derivative of the Soft Riesz field -/

lemma isRieszExponent_two : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩

lemma soft_rieszField_eq_near_add_far {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : Pos) :
    rieszField 2 f t x =
      (∫ z : Pos, spatialDensity f t (x - z) • rkNear 2 z) +
      (∫ y : Pos, spatialDensity f t y • rkFar 2 (x - y)) := by
  have hα : IsRieszExponent (2 : ℝ) := isRieszExponent_two
  obtain ⟨R, hR0, hR⟩ := soft_exists_spatialDensity_bound hf
  have hρint : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    (hf.classical.integrable t ht).integral_prod_left
  have hρcont : Continuous (fun y : Pos => spatialDensity f t y) :=
    soft_spatialDensity_continuous hf ht
  have hN : Integrable (fun y : Pos => spatialDensity f t y • rkNear 2 (x - y)) := by
    have hboundN : Integrable (fun y : Pos => R * ‖rkNear 2 (x - y)‖) (volume : Measure Pos) :=
      ((integrable_rkNear hα.lt_three).comp_sub_left x).norm.const_mul R
    refine hboundN.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkNear 2 (x - y)) (volume : Measure Pos) :=
        ((measurable_rkNear 2).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR t ht y) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
  have hF : Integrable (fun y : Pos => spatialDensity f t y • rkFar 2 (x - y)) := by
    have hboundF : Integrable (fun y : Pos => ‖spatialDensity f t y‖ * B) (volume : Measure Pos) :=
      hρint.norm.mul_const B
    refine hboundF.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar 2 (x - y)) (volume : Measure Pos) :=
        ((measurable_rkFar 2).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
  have hsplit : rieszField 2 f t x =
      (∫ y : Pos, spatialDensity f t y • rkNear 2 (x - y)) +
      (∫ y : Pos, spatialDensity f t y • rkFar 2 (x - y)) := by
    rw [← integral_add hN hF]
    unfold rieszField
    apply integral_congr_ae
    filter_upwards with y
    rw [← smul_add, rkNear_add_rkFar]
  rw [hsplit]
  have hsub : ∀ y : Pos, x - (x - y) = y := fun y => by abel
  have hEqN : (∫ y : Pos, spatialDensity f t y • rkNear 2 (x - y)) =
      ∫ z : Pos, spatialDensity f t (x - z) • rkNear 2 z := by
    simpa [hsub] using (integral_sub_left_eq_self
      (fun z : Pos => spatialDensity f t (x - z) • rkNear 2 z)
      (volume : Measure Pos) x)
  rw [hEqN]

lemma soft_rieszField_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (x : Pos) :
    HasFDerivAt (fun x' : Pos => rieszField 2 f t x') (rieszFieldDeriv 2 f t x) x := by
  have hα : IsRieszExponent (2 : ℝ) := isRieszExponent_two
  let ρ : Pos → ℝ := spatialDensity f t
  let Enear : Pos → Pos := fun x' => ∫ z : Pos, ρ (x' - z) • rkNear 2 z
  let Efar : Pos → Pos := fun x' => ∫ y : Pos, ρ y • rkFar 2 (x' - y)
  have hEq : rieszField 2 f t = fun x' => Enear x' + Efar x' := by
    funext x'
    exact soft_rieszField_eq_near_add_far hf ht x'
  obtain ⟨R, hR0, hR⟩ := soft_exists_spatialDensity_bound hf
  obtain ⟨MD, hMD0, hMD⟩ := soft_exists_spatialDensityDeriv_bound hf
  have hρcont : Continuous ρ := soft_spatialDensity_continuous hf ht
  have hρint : Integrable ρ (volume : Measure Pos) :=
    (hf.classical.integrable t ht).integral_prod_left
  let FN : Pos → Pos → Pos := fun x' z => ρ (x' - z) • rkNear 2 z
  let FN' : Pos → Pos → Pos →L[ℝ] Pos := fun x' z =>
    (spatialDensityDeriv f t (x' - z)).smulRight (rkNear 2 z)
  have hnear_int : ∀ x', Integrable (FN x') (volume : Measure Pos) := by
    intro x'
    have hboundN : Integrable (fun z : Pos => R * ‖rkNear 2 z‖) (volume : Measure Pos) :=
      (integrable_rkNear hα.lt_three).norm.const_mul R
    refine hboundN.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun z : Pos => ρ (x' - z)) (volume : Measure Pos) :=
        (hρcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear 2 z) (volume : Measure Pos) :=
        (measurable_rkNear 2).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with z
      rw [show FN x' z = ρ (x' - z) • rkNear 2 z from rfl, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR t ht (x' - z)) (norm_nonneg _)
  have hnear_deriv : HasFDerivAt Enear
      (∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear 2 z)) x := by
    have aux0 : Continuous fun p : (Pos →L[ℝ] ℝ) × Pos => p.1.smulRight p.2 :=
      (StrongDual.smulRightL ℝ Pos Pos).continuous₂
    have hDcont : Continuous (fun z : Pos => spatialDensityDeriv f t (x - z)) :=
      (soft_spatialDensityDeriv_continuous hf hT0 ht).comp (continuous_const.sub continuous_id)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
      (F := FN) (F' := FN') (bound := fun z => MD * ‖rkNear 2 z‖)
      (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      have hc : Continuous (fun z : Pos => ρ (x' - z)) :=
        hρcont.comp (continuous_const.sub continuous_id)
      have hs : AEStronglyMeasurable (fun z : Pos => ρ (x' - z)) (volume : Measure Pos) :=
        hc.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun z : Pos => rkNear 2 z) (volume : Measure Pos) :=
        (measurable_rkNear 2).aestronglyMeasurable
      exact hs.smul hv
    · exact hnear_int x
    · exact (aux0.comp_aestronglyMeasurable
        (hDcont.aestronglyMeasurable.prodMk (measurable_rkNear 2).aestronglyMeasurable))
    · refine Filter.Eventually.of_forall fun z x' _ => ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hMD t ht (x' - z)) (norm_nonneg _)
    · exact (integrable_rkNear hα.lt_three).norm.const_mul MD
    · refine Filter.Eventually.of_forall fun z x' _ => ?_
      have hsub : HasFDerivAt (fun x' : Pos => x' - z) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const z
      have hcomp := (soft_spatialDensity_hasFDerivAt hf ht (x' - z)).comp x' hsub
      have hc : HasFDerivAt (fun x' : Pos => ρ (x' - z))
          (spatialDensityDeriv f t (x' - z)) x' := by
        simpa [ρ, ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
      have hcs := hc.smul_const (rkNear 2 z)
      simpa [FN', ρ] using hcs
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  let FF : Pos → Pos → Pos := fun x' y => ρ y • rkFar 2 (x' - y)
  let FF' : Pos → Pos → Pos →L[ℝ] Pos := fun x' y =>
    ρ y • fderiv ℝ (rkFar 2) (x' - y)
  have hfar_int : Integrable (FF x) (volume : Measure Pos) := by
    obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
    have hboundF : Integrable (fun y : Pos => ‖ρ y‖ * B) (volume : Measure Pos) :=
      hρint.norm.mul_const B
    refine hboundF.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar 2 (x - y)) (volume : Measure Pos) :=
        ((measurable_rkFar 2).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [show FF x y = ρ y • rkFar 2 (x - y) from rfl, norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
  have hfar_deriv : HasFDerivAt Efar
      (∫ y : Pos, ρ y • fderiv ℝ (rkFar 2) (x - y)) x := by
    have hKd : Continuous (fun y : Pos => fderiv ℝ (rkFar 2) (x - y)) :=
      (continuous_fderiv_rkFar hα.one_lt).comp (continuous_const.sub continuous_id)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
      (F := FF) (F' := FF') (bound := fun y => ‖ρ y‖ * Mfar)
      (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun x' => ?_
      have hc : Continuous (fun y : Pos => rkFar 2 (x' - y)) :=
        (contDiff_rkFar hα.one_lt).continuous.comp (continuous_const.sub continuous_id)
      have hs : AEStronglyMeasurable (fun y : Pos => ρ y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar 2 (x' - y)) (volume : Measure Pos) :=
        hc.aestronglyMeasurable
      exact hs.smul hv
    · exact hfar_int
    · have hs : AEStronglyMeasurable (fun y : Pos => ρ y) (volume : Measure Pos) :=
        hρcont.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => fderiv ℝ (rkFar 2) (x - y))
          (volume : Measure Pos) := hKd.aestronglyMeasurable
      exact hs.smul hv
    · refine Filter.Eventually.of_forall fun y x' _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMfar (x' - y)) (abs_nonneg (ρ y))
    · exact hρint.norm.mul_const Mfar
    · refine Filter.Eventually.of_forall fun y x' _ => ?_
      have hd : DifferentiableAt ℝ (rkFar 2) (x' - y) :=
        ((contDiff_rkFar hα.one_lt).differentiable (by simp)) (x' - y)
      have hsub : HasFDerivAt (fun x' : Pos => x' - y) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const y
      have hcomp := hd.hasFDerivAt.comp x' hsub
      have hc : HasFDerivAt (fun x' : Pos => rkFar 2 (x' - y))
          (fderiv ℝ (rkFar 2) (x' - y)) x' := by
        simpa [ContinuousLinearMap.comp_id, Function.comp_def] using hcomp
      have hcs := hc.const_smul (ρ y)
      have hcs' : HasFDerivAt (fun x'' : Pos => ρ y • rkFar 2 (x'' - y))
          (ρ y • fderiv ℝ (rkFar 2) (x' - y)) x' := by
        have hfun : (fun x'' : Pos => ρ y • rkFar 2 (x'' - y)) =
            ρ y • (fun x'' : Pos => rkFar 2 (x'' - y)) := by
          funext x''; simp
        rw [hfun]
        exact hcs
      simpa [FF, FF'] using hcs'
  have hsum := hnear_deriv.add hfar_deriv
  have hsum' : HasFDerivAt (fun x' : Pos => Enear x' + Efar x')
      ((∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear 2 z)) +
        (∫ y : Pos, ρ y • fderiv ℝ (rkFar 2) (x - y))) x := by
    have hfun : (fun x' : Pos => Enear x' + Efar x') =
        (fun x' : Pos => Enear x') + (fun x' : Pos => Efar x') := by
      funext x'; simp
    rw [hfun]
    exact hsum
  rw [hEq]
  simpa [rieszFieldDeriv, Enear, Efar, ρ] using hsum'

lemma soft_rieszField_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ContinuousOn (fun p : ℝ × Pos => rieszField 2 f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
  simpa [kernelRieszField, rieszField] using
    continuousOn_kernelRieszField_rieszKernel_two hf.regularity

lemma soft_rieszFieldDeriv_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ContinuousOn (fun p : ℝ × Pos => rieszFieldDeriv 2 f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
  have hα : IsRieszExponent (2 : ℝ) := isRieszExponent_two
  let s : Set (ℝ × Pos) := softTimeInterval T0 ×ˢ (univ : Set Pos)
  obtain ⟨MD, hMD0, hMD⟩ := soft_exists_spatialDensityDeriv_bound hf
  have aux0 : Continuous fun q : (Pos →L[ℝ] ℝ) × Pos => q.1.smulRight q.2 :=
    (StrongDual.smulRightL ℝ Pos Pos).continuous₂
  have hnear_cont : ContinuousOn
      (fun p : ℝ × Pos =>
        ∫ z : Pos, (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear 2 z)) s := by
    have hbound : Integrable (fun z : Pos => MD * ‖rkNear 2 z‖) (volume : Measure Pos) :=
      (integrable_rkNear hα.lt_three).norm.const_mul MD
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] Pos) (s := s)
      (F := fun p z => (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear 2 z))
      (bound := fun z => MD * ‖rkNear 2 z‖) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hDc : Continuous (fun z : Pos => spatialDensityDeriv f p.1 (p.2 - z)) :=
        (soft_spatialDensityDeriv_continuous hf hT0 hp.1).comp (continuous_const.sub continuous_id)
      exact aux0.comp_aestronglyMeasurable
        (hDc.aestronglyMeasurable.prodMk (measurable_rkNear 2).aestronglyMeasurable)
    · intro p hp
      filter_upwards with z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hMD p.1 hp.1 (p.2 - z)) (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hbase := soft_spatialDensityDeriv_continuousOn hf hT0
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, p.2 - z)) s :=
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      have hD : ContinuousOn (fun p : ℝ × Pos => spatialDensityDeriv f p.1 (p.2 - z)) s := by
        have hcomp := ContinuousOn.comp
          (g := fun q : ℝ × Pos => spatialDensityDeriv f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, p.2 - z))
          (t := softTimeInterval T0 ×ˢ (univ : Set Pos)) (s := s) hbase hmap
          (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      have hsmulR : Continuous fun q : Pos →L[ℝ] ℝ => q.smulRight (rkNear 2 z) :=
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos).flip (rkNear 2 z)).continuous
      exact hsmulR.comp_continuousOn hD
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := soft_exists_spatialMajorant hf hT0
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  have hfar_cont : ContinuousOn
      (fun p : ℝ × Pos =>
        ∫ y : Pos, spatialDensity f p.1 y • fderiv ℝ (rkFar 2) (p.2 - y)) s := by
    have hbound : Integrable (fun y : Pos => W y * Mfar) (volume : Measure Pos) :=
      hWint.mul_const Mfar
    have h := continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ × Pos) (α := Pos) (G := Pos →L[ℝ] Pos) (s := s)
      (F := fun p y => spatialDensity f p.1 y • fderiv ℝ (rkFar 2) (p.2 - y))
      (bound := fun y => W y * Mfar) ?_ ?_ hbound ?_
    · simpa using h
    · intro p hp
      have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f p.1 y)
          (volume : Measure Pos) :=
        (soft_spatialDensity_continuous hf hp.1).aestronglyMeasurable
      have hv : AEStronglyMeasurable
          (fun y : Pos => fderiv ℝ (rkFar 2) (p.2 - y)) (volume : Measure Pos) :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact hs.smul hv
    · intro p hp
      filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have hWy : 0 ≤ W y := (abs_nonneg _).trans (hWbound p.1 hp.1 y)
      exact mul_le_mul (hWbound p.1 hp.1 y) (hMfar (p.2 - y)) (norm_nonneg _) hWy
    · refine Filter.Eventually.of_forall fun y => ?_
      have hbase := soft_spatialDensity_continuousOn hf.regularity
      have hmap : ContinuousOn (fun p : ℝ × Pos => (p.1, y)) s :=
        (continuous_fst.prodMk continuous_const).continuousOn
      have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y) s := by
        have hcomp := ContinuousOn.comp (g := fun q : ℝ × Pos => spatialDensity f q.1 q.2)
          (f := fun p : ℝ × Pos => (p.1, y)) (t := softTimeInterval T0 ×ˢ (univ : Set Pos))
          (s := s) hbase hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
        simpa [Function.comp_def] using hcomp
      have hk : ContinuousOn
          (fun p : ℝ × Pos => fderiv ℝ (rkFar 2) (p.2 - y)) s :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_snd.sub continuous_const)).continuousOn
      exact hρ.smul hk
  have hsum : ContinuousOn
      (fun p : ℝ × Pos =>
        (∫ z : Pos, (spatialDensityDeriv f p.1 (p.2 - z)).smulRight (rkNear 2 z)) +
        (∫ y : Pos, spatialDensity f p.1 y • fderiv ℝ (rkFar 2) (p.2 - y))) s :=
    hnear_cont.add hfar_cont
  refine hsum.congr ?_
  intro p hp
  rfl

lemma soft_rieszFieldDeriv_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖rieszFieldDeriv 2 f t x‖ ≤ K := by
  have hα : IsRieszExponent (2 : ℝ) := isRieszExponent_two
  obtain ⟨MD, hMD0, hMD⟩ := soft_exists_spatialDensityDeriv_bound hf
  obtain ⟨W, CW, hCW0, hWint, hWbound, hWintρ⟩ := soft_exists_spatialMajorant hf hT0
  obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar hα.one_lt
  have hKn_int : Integrable (fun z : Pos => MD * ‖rkNear 2 z‖) (volume : Measure Pos) :=
    (integrable_rkNear hα.lt_three).norm.const_mul MD
  have hKf_int : Integrable (fun y : Pos => Mfar * W y) (volume : Measure Pos) :=
    hWint.const_mul Mfar
  set Kn : ℝ := ∫ z : Pos, MD * ‖rkNear 2 z‖ with hKn
  set Kf : ℝ := ∫ y : Pos, Mfar * W y with hKf
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hWnonneg : ∀ y : Pos, 0 ≤ W y := fun y => (abs_nonneg _).trans (hWbound 0 h0 y)
  have hKn0 : 0 ≤ Kn := integral_nonneg fun z => mul_nonneg hMD0 (norm_nonneg _)
  have hKf0 : 0 ≤ Kf := integral_nonneg fun y => mul_nonneg hMfar0 (hWnonneg y)
  refine ⟨Kn + Kf, add_nonneg hKn0 hKf0, ?_⟩
  intro t ht x
  have hnear_int : Integrable
      (fun z : Pos => (spatialDensityDeriv f t (x - z)).smulRight (rkNear 2 z))
      (volume : Measure Pos) := by
    have hb := (integrable_rkNear hα.lt_three).norm.const_mul MD
    refine hb.mono' ?_ ?_
    · have hDc : Continuous (fun z : Pos => spatialDensityDeriv f t (x - z)) :=
        (soft_spatialDensityDeriv_continuous hf hT0 ht).comp (continuous_const.sub continuous_id)
      have haux : Continuous fun q : (Pos →L[ℝ] ℝ) × Pos => q.1.smulRight q.2 :=
        (StrongDual.smulRightL ℝ Pos Pos).continuous₂
      exact haux.comp_aestronglyMeasurable
        (hDc.aestronglyMeasurable.prodMk (measurable_rkNear 2).aestronglyMeasurable)
    · filter_upwards with z
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hMD t ht (x - z)) (norm_nonneg _)
  have hfar_int : Integrable
      (fun y : Pos => spatialDensity f t y • fderiv ℝ (rkFar 2) (x - y))
      (volume : Measure Pos) := by
    have hb : Integrable (fun y : Pos => Mfar * W y) (volume : Measure Pos) :=
      hWint.const_mul Mfar
    refine hb.mono' ?_ ?_
    · have hρ : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y) (volume : Measure Pos) :=
        (soft_spatialDensity_continuous hf ht).aestronglyMeasurable
      have hk : AEStronglyMeasurable (fun y : Pos => fderiv ℝ (rkFar 2) (x - y))
          (volume : Measure Pos) :=
        ((continuous_fderiv_rkFar hα.one_lt).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact hρ.smul hk
    · filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |spatialDensity f t y| ≤ W y := hWbound t ht y
      have h2 : ‖fderiv ℝ (rkFar 2) (x - y)‖ ≤ Mfar := hMfar (x - y)
      calc |spatialDensity f t y| * ‖fderiv ℝ (rkFar 2) (x - y)‖
          ≤ W y * Mfar := mul_le_mul h1 h2 (norm_nonneg _) (hWnonneg y)
        _ = Mfar * W y := mul_comm _ _
  have hnear_le : ‖∫ z : Pos, (spatialDensityDeriv f t (x - z)).smulRight (rkNear 2 z)‖ ≤ Kn := by
    calc _ ≤ ∫ z : Pos, ‖(spatialDensityDeriv f t (x - z)).smulRight (rkNear 2 z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Pos, MD * ‖rkNear 2 z‖ := by
          refine integral_mono hnear_int.norm hKn_int ?_
          intro z
          change ‖(spatialDensityDeriv f t (x - z)).smulRight (rkNear 2 z)‖ ≤ MD * ‖rkNear 2 z‖
          rw [ContinuousLinearMap.norm_smulRight_apply]
          exact mul_le_mul_of_nonneg_right (hMD t ht (x - z)) (norm_nonneg _)
      _ = Kn := rfl
  have hfar_le : ‖∫ y : Pos, spatialDensity f t y • fderiv ℝ (rkFar 2) (x - y)‖ ≤ Kf := by
    calc _ ≤ ∫ y : Pos, ‖spatialDensity f t y • fderiv ℝ (rkFar 2) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos, Mfar * W y := by
          refine integral_mono hfar_int.norm hKf_int ?_
          intro y
          change ‖spatialDensity f t y • fderiv ℝ (rkFar 2) (x - y)‖ ≤ Mfar * W y
          rw [norm_smul, Real.norm_eq_abs]
          have h1 : |spatialDensity f t y| ≤ W y := hWbound t ht y
          have h2 : ‖fderiv ℝ (rkFar 2) (x - y)‖ ≤ Mfar := hMfar (x - y)
          calc |spatialDensity f t y| * ‖fderiv ℝ (rkFar 2) (x - y)‖
              ≤ W y * Mfar := mul_le_mul h1 h2 (norm_nonneg _) (hWnonneg y)
            _ = Mfar * W y := mul_comm _ _
      _ = Kf := rfl
  refine (norm_add_le _ _).trans ?_
  simpa [rieszFieldDeriv] using add_le_add hnear_le hfar_le

/-! ## The clamped Soft Vlasov field and its flow -/

/-- The exact Coulomb field of `f`, clamped to `[0,T0]` and extended to all
real times. -/
noncomputable def softFrameField (T0 : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  rieszField 2 f (softTimeClamp T0 t) x

/-- The Vlasov field `(v, E_t(x))` of the clamped exact Coulomb field. -/
noncomputable def softFrameVF (T0 : ℝ) (f : ℝ → Phase → ℝ) : ℝ → Phase → Phase :=
  CoulombCutoff.vlasovField (softFrameField T0 f)

lemma softFrameField_continuous {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    Continuous (fun p : ℝ × Pos => softFrameField T0 f p.1 p.2) := by
  have hbase := soft_rieszField_continuousOn hf
  have hmap : Continuous (fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2)) :=
    ((continuous_softTimeClamp T0).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszField 2 f q.1 q.2)
    (f := fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2))
    (t := softTimeInterval T0 ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hbase hmap.continuousOn
    (fun p _ => ⟨softTimeClamp_mem hT0 p.1, mem_univ _⟩)
  simpa [softFrameField, Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma softFrameField_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (t : ℝ) (x : Pos) :
    HasFDerivAt (softFrameField T0 f t) (rieszFieldDeriv 2 f (softTimeClamp T0 t) x) x :=
  soft_rieszField_hasFDerivAt hf hT0 (softTimeClamp_mem hT0 t) x

lemma softFrameField_fderiv_continuous {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    Continuous fun p : ℝ × Pos => fderiv ℝ (softFrameField T0 f p.1) p.2 := by
  have hfun : (fun p : ℝ × Pos => fderiv ℝ (softFrameField T0 f p.1) p.2) =
      fun p : ℝ × Pos => rieszFieldDeriv 2 f (softTimeClamp T0 p.1) p.2 := by
    funext p
    exact (softFrameField_hasFDerivAt hf hT0 p.1 p.2).fderiv
  rw [hfun]
  have hbase := soft_rieszFieldDeriv_continuousOn hf hT0
  have hmap : Continuous (fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2)) :=
    ((continuous_softTimeClamp T0).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszFieldDeriv 2 f q.1 q.2)
    (f := fun p : ℝ × Pos => (softTimeClamp T0 p.1, p.2))
    (t := softTimeInterval T0 ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hbase hmap.continuousOn
    (fun p _ => ⟨softTimeClamp_mem hT0 p.1, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

lemma softFrameField_fderiv_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ∃ K : NNReal, ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (softFrameField T0 f t) x‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := soft_rieszFieldDeriv_bound hf hT0
  refine ⟨⟨K, hK0⟩, fun t x => ?_⟩
  rw [(softFrameField_hasFDerivAt hf hT0 t x).fderiv]
  exact hK (softTimeClamp T0 t) (softTimeClamp_mem hT0 t) x

lemma softFrameField_lipschitz {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ∃ L : NNReal, ∀ t, LipschitzWith L (softFrameField T0 f t) := by
  obtain ⟨K, hK⟩ := softFrameField_fderiv_bound hf hT0
  refine ⟨K, fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable
    (F := softFrameField T0 f) (fun t x => (softFrameField_hasFDerivAt hf hT0 t x).differentiableAt) hK t⟩

lemma softFrameVF_facts {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    Continuous (Function.uncurry (softFrameVF T0 f)) ∧
    (∀ t, Differentiable ℝ (softFrameVF T0 f t)) ∧
    Continuous (fun p : ℝ × Phase => fderiv ℝ (softFrameVF T0 f p.1) p.2) ∧
    ∃ K : NNReal, ∀ (t : ℝ) (z : Phase),
      ‖fderiv ℝ (softFrameVF T0 f t) z‖ ≤ K := by
  have hGc : Continuous (fun p : ℝ × Pos => softFrameField T0 f p.1 p.2) :=
    softFrameField_continuous hf hT0
  have hGd : ∀ t, Differentiable ℝ (softFrameField T0 f t) := fun t x =>
    (softFrameField_hasFDerivAt hf hT0 t x).differentiableAt
  have hDG : Continuous (fun p : ℝ × Pos => fderiv ℝ (softFrameField T0 f p.1) p.2) :=
    softFrameField_fderiv_continuous hf hT0
  obtain ⟨K', hK'⟩ := softFrameField_fderiv_bound hf hT0
  have hFd : ∀ t, Differentiable ℝ (softFrameVF T0 f t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := softFrameField T0 f)
      (hGd t z.1).hasFDerivAt).differentiableAt
  refine ⟨continuous_uncurry_vlasovField hGc, hFd,
    continuous_fderiv_vlasovField hGd hDG, ⟨1 + (K' : ℝ), by positivity⟩, fun t z => ?_⟩
  have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := softFrameField T0 f) (hGd t) z
  have h2 := hK' t z.1
  change ‖fderiv ℝ (CoulombCutoff.vlasovField (softFrameField T0 f) t) z‖ ≤ 1 + (K' : ℝ)
  linarith

/-- Generic measure-preserving push-forward of a density. -/
lemma soft_mp_withDensity {g : Phase → Phase} (hg : MeasurePreserving g volume volume)
    {p q : Phase → ℝ} (hp : Measurable (fun w => ENNReal.ofReal (p w)))
    (hpq : ∀ z, q z = p (g z)) :
    MeasurePreserving g (volume.withDensity (fun z => ENNReal.ofReal (q z)))
      (volume.withDensity (fun w => ENNReal.ofReal (p w))) := by
  refine ⟨hg.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hg.measurable hS, withDensity_apply _ (hg.measurable hS),
    withDensity_apply _ hS]
  calc ∫⁻ z in g ⁻¹' S, ENNReal.ofReal (q z)
      = ∫⁻ z, (g ⁻¹' S).indicator (fun z => ENNReal.ofReal (q z)) z :=
        (lintegral_indicator (hg.measurable hS) _).symm
    _ = ∫⁻ z, S.indicator (fun w => ENNReal.ofReal (p w)) (g z) :=
        lintegral_congr fun z => by
          by_cases hz : g z ∈ S <;> simp [Set.indicator, hz, hpq]
    _ = ∫⁻ w, S.indicator (fun w => ENNReal.ofReal (p w)) w :=
        hg.lintegral_comp (hp.indicator hS)
    _ = ∫⁻ w in S, ENNReal.ofReal (p w) := lintegral_indicator hS _

lemma soft_density_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((hf.regularity.slice_contDiff t ht).continuous.measurable).ennreal_ofReal

/-- The density identity along the clamped Soft characteristics:
`f_0(z) = f_t(Φ_{t,0} z)` for `t ∈ [0,T0]`. -/
lemma softFrame_density_identity {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (_hT0 : 0 < T0)
    {φ : ℝ → ℝ → Phase → Phase}
    (hφ : CoulombCutoff.IsTimeDepFlow (softFrameVF T0 f) φ)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (z : Phase) :
    f 0 z = f t (φ t 0 z) := by
  have hcurve : ∀ r, HasDerivAt (fun r' => φ r' 0 z)
      (softFrameVF T0 f r (φ r 0 z)) r := fun r => hφ.deriv 0 z r
  have hcurveC : Continuous (fun r => φ r 0 z) :=
    continuous_iff_continuousAt.2 fun r => (hcurve r).continuousAt
  have hmaps : ∀ r ∈ softTimeInterval T0,
      (r, φ r 0 z) ∈ softTimeInterval T0 ×ˢ (univ : Set Phase) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hgC : ContinuousOn (fun r => f r (φ r 0 z)) (softTimeInterval T0) := by
    have hc : Continuous (fun r : ℝ => (r, φ r 0 z)) := continuous_id.prodMk hcurveC
    exact (hf.classical.contDiffOn.continuousOn).comp hc.continuousOn hmaps
  have hdiff : ∀ r ∈ softTimeInterval T0,
      HasDerivWithinAt (fun r' => f r' (φ r' 0 z)) 0 (softTimeInterval T0) r := by
    intro r hr
    have hcur : HasDerivWithinAt (fun r' : ℝ => (r', φ r' 0 z))
        ((1 : ℝ), softFrameVF T0 f r (φ r 0 z))
        (softTimeInterval T0) r :=
      ((hasDerivAt_id r).prodMk (hcurve r)).hasDerivWithinAt
    have hFD := ((hf.classical.contDiffOn.differentiableOn (by norm_num))
      (r, φ r 0 z) (hmaps r hr)).hasFDerivWithinAt
    have hcomp := hFD.comp_hasDerivWithinAt r hcur (fun r' hr' => hmaps r' hr')
    have hvec : ((1 : ℝ), softFrameVF T0 f r (φ r 0 z)) =
        ((1 : ℝ), (velocity (φ r 0 z), rieszField 2 f r (position (φ r 0 z)))) := by
      simp [softFrameVF, softFrameField, CoulombCutoff.vlasovField,
        softTimeClamp_eq_of_mem hr, velocity, position]
    have heq : fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
        ((softTimeInterval T0) ×ˢ Set.univ) (r, φ r 0 z)
        (1, (velocity (φ r 0 z), rieszField 2 f r (position (φ r 0 z)))) = 0 := by
      simpa [kernelRieszField, rieszField] using
        hf.classical.equation r hr (φ r 0 z)
    rw [hvec, heq] at hcomp
    exact hcomp
  have hder : ∀ x ∈ Ico (0 : ℝ) T0,
      HasDerivWithinAt (fun r' => f r' (φ r' 0 z)) 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ softTimeInterval T0 := ⟨hx.1, hx.2.le⟩
    refine (hdiff x hxI).mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) ?_
    intro y hy
    exact ⟨le_trans hx.1 hy.1, hy.2⟩
  have hconst := constant_of_has_deriv_right_zero hgC hder t ht
  have h0 := hφ.self 0 z
  simp only [h0] at hconst
  exact hconst.symm

/-! ## Existence of the Soft Vlasov frame fields -/

/-- Raw field package of a soft Vlasov frame on `[0,T0]`, with the same
fields as `IsSoftVlasovFrameOn` of `Soft/ExactCoulomb.lean`.  This structure
is defined here so that the proof file depends only on definitions. -/
structure SoftVlasovFrameFields (T0 : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  identity : ∀ s ∈ softTimeInterval T0, ∀ z : Phase, Φ s s z = z
  composition : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0,
    ∀ r ∈ softTimeInterval T0, ∀ z : Phase, Φ t s (Φ s r z) = Φ t r z
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ p.1 0 p.2)
    ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase))
  contDiffOn_backward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
    ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase))
  deriv : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
    HasDerivWithinAt (fun r : ℝ => Φ r s z)
      (vlasovField 2 f t (Φ t s z)) (softTimeInterval T0) t
  pushes_measure : ∀ t ∈ softTimeInterval T0,
    MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t)
  pushes_measure_backward : ∀ t ∈ softTimeInterval T0,
    MeasurePreserving (Φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0)

/-- **Existence of the soft Vlasov frame fields on `[0,T0]`.** -/
theorem softVlasovFrame_fields {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, SoftVlasovFrameFields T0 f Φ := by
  obtain ⟨hFc, hFd, hDF, K, hKb⟩ := softFrameVF_facts hf hT0
  obtain ⟨L, hL⟩ := softFrameField_lipschitz hf hT0
  have hLip : ∀ t, LipschitzWith (max 1 L) (softFrameVF T0 f t) := fun t =>
    CoulombCutoff.lipschitzWith_vlasovField hL t
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hFc hLip
  have hcomp : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0,
      ∀ r ∈ softTimeInterval T0, ∀ z : Phase, φ t s (φ s r z) = φ t r z := by
    intro t ht s hs r hr z
    exact (CoulombCutoff.timedepFlow_comp hFc hLip hφ t s r z).symm
  have hcontF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 0 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    (contDiff_timedepFlow_final hFc hFd hDF hKb hφ 0).contDiffOn
  have hbackF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ 0).1.contDiffOn
  have hderiv : ∀ t ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => φ r s z)
        (vlasovField 2 f t (φ t s z)) (softTimeInterval T0) t := by
    intro t ht s hs z
    have hder := hφ.deriv s z t
    have hval : softFrameVF T0 f t (φ t s z) = vlasovField 2 f t (φ t s z) := by
      simp [softFrameVF, softFrameField, CoulombCutoff.vlasovField, vlasovField,
        softTimeClamp_eq_of_mem ht, velocity, position]
    rw [← hval]
    exact hder.hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hflowMP : ∀ t s : ℝ, MeasurePreserving (φ t s) (volume : Measure Phase) volume := by
    intro t s
    exact CoulombCutoff.vlasovFlow_measurePreserving (softFrameField_continuous hf hT0) hL hφ t s
  have hpush : ∀ t ∈ softTimeInterval T0,
      MeasurePreserving (φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t) := by
    intro t ht
    refine soft_mp_withDensity (hflowMP t 0) (soft_density_measurable hf ht) ?_
    intro z
    exact softFrame_density_identity hf hT0 hφ ht z
  have hback : ∀ t ∈ softTimeInterval T0,
      MeasurePreserving (φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0) := by
    intro t ht
    refine soft_mp_withDensity (hflowMP 0 t) (soft_density_measurable hf h0) ?_
    intro w
    have h1 := softFrame_density_identity hf hT0 hφ ht (φ 0 t w)
    have h2 : φ t 0 (φ 0 t w) = w := by
      have hc := hcomp t ht 0 h0 t ht w
      rw [hφ.self t w] at hc
      exact hc
    rw [h2] at h1
    exact h1.symm
  refine ⟨φ, ?_⟩
  exact
    { identity := fun s hs z => hφ.self s z
      composition := hcomp
      contDiffOn := hcontF
      contDiffOn_backward := hbackF
      deriv := hderiv
      pushes_measure := hpush
      pushes_measure_backward := hback }

/-! ## Interval conversions between `profileTimeInterval` and `softTimeInterval` -/

/-- Restriction of a soft frame to a shorter time interval `[0,T1] ⊆ [0,T0]`. -/
theorem SoftVlasovFrameFields.mono {T0 T1 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : SoftVlasovFrameFields T0 f Φ) (hT : T1 ≤ T0) :
    SoftVlasovFrameFields T1 f Φ where
  identity := fun s hs z => h.identity s ⟨hs.1, hs.2.trans hT⟩ z
  composition := fun t ht s hs r hr z =>
    h.composition t ⟨ht.1, ht.2.trans hT⟩ s ⟨hs.1, hs.2.trans hT⟩ r
      ⟨hr.1, hr.2.trans hT⟩ z
  contDiffOn := by
    refine h.contDiffOn.mono ?_
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2⟩
  contDiffOn_backward := by
    refine h.contDiffOn_backward.mono ?_
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2⟩
  deriv := by
    intro t ht s hs z
    have hsub : softTimeInterval T1 ⊆ softTimeInterval T0 := by
      intro r hr
      exact ⟨hr.1, hr.2.trans hT⟩
    exact (h.deriv t ⟨ht.1, ht.2.trans hT⟩ s ⟨hs.1, hs.2.trans hT⟩ z).mono hsub
  pushes_measure := fun t ht => h.pushes_measure t ⟨ht.1, ht.2.trans hT⟩
  pushes_measure_backward := fun t ht =>
    h.pushes_measure_backward t ⟨ht.1, ht.2.trans hT⟩

/-- Exact interval conversion: for `1 < T0`, `profileTimeInterval (T0 - 1)`
is `softTimeInterval T0`. -/
theorem profileTimeInterval_sub_one_eq_softTimeInterval {T0 : ℝ} (_hT0 : 1 < T0) :
    profileTimeInterval (T0 - 1) = softTimeInterval T0 := by
  unfold profileTimeInterval softTimeInterval
  congr 1
  ring

/-- `profileTimeInterval T` is definitionally `softTimeInterval (T + 1)`. -/
lemma profileTimeInterval_eq_softTimeInterval (T : ℝ) :
    profileTimeInterval T = softTimeInterval (T + 1) := rfl

/-- The converse conversion for `T0 > 1`. -/
lemma softTimeInterval_eq_profileTimeInterval {T0 : ℝ} (hT0 : 1 < T0) :
    softTimeInterval T0 = profileTimeInterval (T0 - 1) :=
  (profileTimeInterval_sub_one_eq_softTimeInterval hT0).symm

/-- A Vlasov frame on `profileTimeInterval (T0 - 1)` is a soft frame on
`softTimeInterval T0` when `1 < T0`. -/
theorem SoftVlasovFrameFields.ofIsVlasovFrame {T0 : ℝ} (hT0 : 1 < T0)
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovFrame 2 (T0 - 1) f Φ) :
    SoftVlasovFrameFields T0 f Φ := by
  have hI : profileTimeInterval (T0 - 1) = softTimeInterval T0 :=
    profileTimeInterval_sub_one_eq_softTimeInterval hT0
  refine
    { identity := ?_
      composition := ?_
      contDiffOn := ?_
      contDiffOn_backward := ?_
      deriv := ?_
      pushes_measure := ?_
      pushes_measure_backward := ?_ }
  · intro s hs z
    exact h.characteristics.identity s (by rwa [hI]) z
  · intro t ht s hs r hr z
    exact h.characteristics.composition t (by rwa [hI]) s (by rwa [hI]) r
      (by rwa [hI]) z
  · have := h.characteristics.contDiffOn
    rwa [hI] at this
  · have := h.characteristics.contDiffOn_backward
    rwa [hI] at this
  · intro t ht s hs z
    have hd := h.characteristics.deriv t (by rwa [hI]) s (by rwa [hI]) z
    rwa [hI] at hd
  · intro t ht
    exact h.pushes_measure t (by rwa [hI])
  · intro t ht
    exact h.pushes_measure_backward t (by rwa [hI])

/-- A soft frame on `[0,T0]` gives a Vlasov frame on `profileTimeInterval T`
whenever `T + 1 ≤ T0`. -/
theorem SoftVlasovFrameFields.toIsVlasovFrame {T0 T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : SoftVlasovFrameFields T0 f Φ) (hT : T + 1 ≤ T0) :
    IsVlasovFrame 2 T f Φ := by
  have hsub : profileTimeInterval T ⊆ softTimeInterval T0 := by
    intro r hr
    exact ⟨hr.1, hr.2.trans hT⟩
  refine ⟨?_, ?_, ?_⟩
  · refine
      { identity := fun s hs z => h.identity s (hsub hs) z
        composition := fun t ht s hs r hr z =>
          h.composition t (hsub ht) s (hsub hs) r (hsub hr) z
        contDiffOn := by
          refine h.contDiffOn.mono ?_
          intro p hp
          exact ⟨hsub hp.1, hp.2⟩
        contDiffOn_backward := by
          refine h.contDiffOn_backward.mono ?_
          intro p hp
          exact ⟨hsub hp.1, hp.2⟩
        deriv := fun t ht s hs z => (h.deriv t (hsub ht) s (hsub hs) z).mono hsub }
  · intro t ht
    exact h.pushes_measure t (hsub ht)
  · intro t ht
    exact h.pushes_measure_backward t (hsub ht)
