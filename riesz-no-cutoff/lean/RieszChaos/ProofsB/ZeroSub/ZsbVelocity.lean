module

public import RieszChaos.ProofsB.ZeroSub.ZsbDensity

/-! # Regularised single-row kernels with separately specified transport

Adapted from the positive centring and regularised kernel proofs using
only the slice and frame properties. Constants here are for a fixed row.
-/
@[expose] public section

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zsb_pr_score_inner {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hne : f t z ≠ 0 := (h.positive t ht z).ne'
  have hd : Differentiable ℝ (f t) := (h.contDiff_two t ht).differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp

theorem zsb_pr_velocity_pointwise {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (G : Pos → Pos) (z : Phase) :
    f t z * ⟪velocityScore f t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1) := by
  rw [zsb_pr_score_inner h ht z (G z.1)]
  exact pr_clm_expand ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)

theorem zsb_pr_velocity_centring {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    ∫ z : Phase, ⟪velocityScore f t z, G z.1⟫_ℝ ∂(vlasovMeasure f t) = 0 := by
  rw [zsb_pr_vlasov_integral h ht]
  simp_rw [smul_eq_mul]
  have hD : Differentiable ℝ (f t) := (h.contDiff_two t ht).differentiable (by simp)
  have hcD : Continuous (fderiv ℝ (f t)) :=
    (h.contDiff_two t ht).continuous_fderiv (by simp)
  obtain ⟨C, hC0, hCf⟩ := zsb_pr_decay_value h
  obtain ⟨C1, hC10, hC1⟩ := zsb_pr_decay_fderiv h
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * f t z) := by
    intro i
    refine pr_integrable_of_G_bound (M := C) hG ?_ hC0 ?_
    · exact ((hmG i).mul (h.contDiff_two t ht).continuous.measurable).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      calc ‖(G z.1) i * f t z‖ = ‖(G z.1) i‖ * ‖f t z‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * (C * japaneseBracket z ^ (-(8 : ℝ))) :=
            mul_le_mul h1 (hCf t ht z) (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine pr_integrable_of_G_bound (M := C1 * K) hG ?_ (mul_nonneg hC10 (norm_nonneg _)) ?_
    · exact ((hmG i).mul ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      have h2 : ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ ≤
          (C1 * japaneseBracket z ^ (-(8 : ℝ))) * K := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hC1 t ht z) le_rfl (norm_nonneg _)
          (mul_nonneg hC10 (Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _))
      calc ‖(G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖
          = ‖(G z.1) i‖ * ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * ((C1 * japaneseBracket z ^ (-(8 : ℝ))) * K) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = C1 * K * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  simp_rw [zsb_pr_velocity_pointwise h ht G]
  rw [integral_finsetSum _ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (c := fun z => (G z.1) i) (F := f t)
    (dir := (0, EuclideanSpace.single i 1)) hD (fun z s => by simp) (hint1 i) (hint2 i)

theorem zsb_regularisedLinearisedKernel_separatelyCentred_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : ZsbSlice α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t)
      (regularisedLinearisedKernel α χ R f t) := by
  have hKm := pr_regKernel_measurable (α := α) hχ hR
  have hKb : ∀ y, ‖regularisedKernel α χ R y‖ ≤ R ^ (-α) := pr_regKernel_bound hα hχ hR
  have hM0 : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR.le _
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z' : Phase, ⟪velocityScore f t z,
        regularisedKernel α χ R (z.1 - z'.1) -
          ∫ y : Pos, spatialDensity f t y • regularisedKernel α χ R (z.1 - y)⟫_ℝ
        ∂(vlasovMeasure f t) = 0
    rw [integral_inner (zsb_pr_mean_integrable h ht hKm hKb z.1),
      zsb_pr_mean_second_bounded h ht hKm hKb z.1, inner_zero_right]
  · show ∫ z : Phase, ⟪velocityScore f t z,
        regularisedKernel α χ R (z.1 - z'.1) - regularisedRieszField α χ R f t z.1⟫_ℝ
        ∂(vlasovMeasure f t) = 0
    have hGm : Measurable (fun x : Pos =>
        regularisedKernel α χ R (x - z'.1) - regularisedRieszField α χ R f t x) :=
      (hKm.comp (measurable_id.sub_const _)).sub (zsb_pr_kernel_field_measurable h ht hKm)
    have hGb : ∀ x : Pos, ‖regularisedKernel α χ R (x - z'.1) -
        regularisedRieszField α χ R f t x‖ ≤ R ^ (-α) + R ^ (-α) := fun x =>
      (norm_sub_le _ _).trans (add_le_add (hKb _) (zsb_pr_kernel_field_bound h ht hKb x))
    exact zsb_pr_velocity_centring h ht hGm (pr_bounded_weight_integrable hGm hGb)

theorem zsb_pr_score_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (B : ZsbSlice α T f) :
    ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  set S := profileTimeInterval T ×ˢ (univ : Set Phase) with hS
  have hSdiff : UniqueDiffOn ℝ S := by
    apply UniqueDiffOn.prod
    · exact uniqueDiffOn_Icc (by linarith [B.hT])
    · exact uniqueDiffOn_univ
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f q.1 q.2) S := B.contDiffOn
  let J : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  let D : ℝ × Phase → (Pos →L[ℝ] ℝ) := fun p =>
    (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S p).comp J
  have hD : ContinuousOn D S :=
    (hF.continuousOn_fderivWithin hSdiff (by norm_num)).clm_comp continuousOn_const
  have hkey : ∀ p ∈ S, velocityScore f p.1 p.2 =
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p) := by
    rintro ⟨t, z⟩ hp
    have ht : t ∈ profileTimeInterval T := hp.1
    have hpos : 0 < f t z := B.positive t ht z
    have hQ : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)) J z.2 := by
      have h1 : HasFDerivAt (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase))
          ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)))
          z.2 :=
        (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
      convert h1 using 1
      refine ContinuousLinearMap.ext fun w => ?_
      simp [J]
    have hQS : ∀ w : Pos, ((t, (z.1, w)) : ℝ × Phase) ∈ S := fun w => ⟨ht, mem_univ _⟩
    have hFd : HasFDerivWithinAt (fun q : ℝ × Phase => f q.1 q.2)
        (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)) S (t, z) :=
      (hF.differentiableOn (by norm_num) (t, z) hp).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt ((fun q : ℝ × Phase => f q.1 q.2) ∘
        (fun w : Pos => ((t, (z.1, w)) : ℝ × Phase)))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) univ z.2 :=
      HasFDerivWithinAt.comp z.2 hFd hQ.hasFDerivWithinAt (fun w _ => hQS w)
    have hG : HasFDerivAt (fun w : Pos => f t (z.1, w))
        ((fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J) z.2 :=
      hasFDerivWithinAt_univ.1 hcomp
    have hlog := hG.log (show f t (z.1, z.2) ≠ 0 from hpos.ne')
    rw [velocityScore_of_pos f t z hpos]
    unfold gradient
    have hfd : fderiv ℝ (fun w : Pos => Real.log (f t (z.1, w))) z.2 =
        (f t z)⁻¹ • (fderivWithin ℝ (fun q : ℝ × Phase => f q.1 q.2) S (t, z)).comp J :=
      hlog.fderiv
    rw [hfd, map_smul]
  have hcont : ContinuousOn (fun p : ℝ × Phase =>
      (f p.1 p.2)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm (D p)) S :=
    ((hF.continuousOn.inv₀ (fun p hp => (B.positive p.1 hp.1 p.2).ne')).smul
      ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hD))
  exact hcont.congr (fun p hp => hkey p hp)

#print axioms zsb_pr_score_inner
#print axioms zsb_pr_velocity_pointwise
#print axioms zsb_pr_velocity_centring
#print axioms zsb_regularisedLinearisedKernel_separatelyCentred_proof
#print axioms zsb_pr_score_continuousOn

end RieszChaos.ProofsB
