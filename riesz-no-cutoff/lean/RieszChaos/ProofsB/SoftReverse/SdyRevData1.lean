module

public import RieszChaos.ProofsB.SoftReverse.SdyRevFrame2
public import RieszChaos.ProofsB.SoftReverse.SdyMono

/-! # Reversed classical solution, regularity and decay (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdyFlip_contDiff_top : ContDiff ℝ (⊤ : ℕ∞) sdyFlip :=
  sdyFlipE.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

/-- The reversed profile is jointly `C¹` on `[0,t₀] × Phase`. -/
lemma sdy_rev_joint {T t₀ : ℝ} {g : ℝ → Phase → ℝ} (hg : ContDiffOn ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)
    (softTimeInterval T ×ˢ (Set.univ : Set Phase))) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => sdyRevG t₀ g p.1 p.2)
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) := by
  have hι : ContDiffOn ℝ 1 (fun p : ℝ × Phase => ((t₀ - p.1, sdyFlip p.2) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) :=
    ((contDiff_const.sub contDiff_fst).contDiffOn).prodMk
      (sdyFlip_contDiff.comp contDiff_snd).contDiffOn
  have hιm : MapsTo (fun p : ℝ × Phase => ((t₀ - p.1, sdyFlip p.2) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase))
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    fun p hp => ⟨sdy_rev_mem h0 ht hp.1, trivial⟩
  exact hg.comp hι hιm

/-- The Vlasov equation of the reversed profile, from that of the profile at `(t₀ - t, flip z)`. -/
lemma sdy_rev_equation {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    (hc : IsClassicalVlasovWithKernelOnInterval K T g) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (t : ℝ) (ht' : t ∈ softTimeInterval t₀) (z : Phase) :
    fderivWithin ℝ (fun p : ℝ × Phase => sdyRevG t₀ g p.1 p.2)
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, kernelRieszField K (sdyRevG t₀ g) t (position z))) = 0 := by
  have hτ : t₀ - t ∈ softTimeInterval T := sdy_rev_mem h0 ht ht'
  have hMmaps : MapsTo (fun p : ℝ × Phase => ((t₀ - p.1, sdyFlip p.2) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase))
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    fun p hp => ⟨sdy_rev_mem h0 ht hp.1, trivial⟩
  have hMt : ((t₀ - t, sdyFlip z) : ℝ × Phase) ∈ softTimeInterval T ×ˢ (Set.univ : Set Phase) :=
    ⟨hτ, trivial⟩
  have hF_hd : HasFDerivWithinAt (fun q : ℝ × Phase => g q.1 q.2)
      (fderivWithin ℝ (fun q : ℝ × Phase => g q.1 q.2)
        (softTimeInterval T ×ˢ (Set.univ : Set Phase)) (t₀ - t, sdyFlip z))
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) (t₀ - t, sdyFlip z) :=
    (hc.contDiffOn.differentiableOn one_ne_zero _ hMt).hasFDerivWithinAt
  have hMd : HasFDerivAt (fun p : ℝ × Phase => ((t₀ - p.1, sdyFlip p.2) : ℝ × Phase))
      ((-(ContinuousLinearMap.fst ℝ ℝ Phase)).prod
        ((sdyFlipE.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ ℝ Phase))) (t, z) := by
    have h1 : HasFDerivAt (fun p : ℝ × Phase => t₀ - p.1) (-(ContinuousLinearMap.fst ℝ ℝ Phase))
        (t, z) := (hasFDerivAt_fst).const_sub t₀
    have h2 : HasFDerivAt (fun p : ℝ × Phase => sdyFlip p.2)
        ((sdyFlipE.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ ℝ Phase)) (t, z) :=
      (sdyFlipE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp (t, z)
        hasFDerivAt_snd
    exact h1.prodMk h2
  have hcomp := hF_hd.comp (t, z) (hMd.hasFDerivWithinAt (s := softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)))
    hMmaps
  have huniq : UniqueDiffWithinAt ℝ (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) (t, z) :=
    ((uniqueDiffOn_Icc h0).prod uniqueDiffOn_univ) (t, z) ⟨ht', Set.mem_univ z⟩
  have hfd := hcomp.fderivWithin huniq
  have hfun : (fun p : ℝ × Phase => sdyRevG t₀ g p.1 p.2) =
      (fun q : ℝ × Phase => g q.1 q.2) ∘ (fun p : ℝ × Phase => ((t₀ - p.1, sdyFlip p.2) : ℝ × Phase)) :=
    rfl
  rw [hfun, hfd, ContinuousLinearMap.comp_apply]
  have hw : ((-(ContinuousLinearMap.fst ℝ ℝ Phase)).prod
        ((sdyFlipE.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ ℝ Phase)))
      (1, (velocity z, kernelRieszField K (sdyRevG t₀ g) t (position z))) =
      (-1 : ℝ) • (1, (velocity (sdyFlip z), kernelRieszField K g (t₀ - t) (position (sdyFlip z)))) := by
    rw [sdy_kernelRieszField_rev, sdyFlip_position]
    simp [sdyFlipE_apply, sdyFlip, velocity]
  rw [hw, map_smul]
  have hEq := hc.equation (t₀ - t) hτ (sdyFlip z)
  rw [hEq, smul_zero]

/-- The reversed profile is a classical solution of the Vlasov equation on `[0,t₀]`. -/
theorem sdy_rev_classical {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    (hc : IsClassicalVlasovWithKernelOnInterval K T g) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    IsClassicalVlasovWithKernelOnInterval K t₀ (sdyRevG t₀ g) where
  contDiffOn := sdy_rev_joint hc.contDiffOn h0 ht
  integrable := fun t ht' => by
    have := (sdy_flip_measurePreserving).integrable_comp_of_integrable
      (hc.integrable (t₀ - t) (sdy_rev_mem h0 ht ht'))
    exact this
  spatialDensity_integrable := fun t ht' x => by
    have := (Measure.measurePreserving_neg (volume : Measure Pos)).integrable_comp_of_integrable
      (hc.spatialDensity_integrable (t₀ - t) (sdy_rev_mem h0 ht ht') x)
    exact this
  field_integrable := fun t ht' x => by
    have := hc.field_integrable (t₀ - t) (sdy_rev_mem h0 ht ht') x
    simpa only [sdy_spatialDensity_rev] using this
  equation := fun t ht' z => sdy_rev_equation hc h0 ht t ht' z

/-- The regularity of the reversed profile. -/
theorem sdy_rev_regularity {T t₀ : ℝ} {g : ℝ → Phase → ℝ} (hg : SoftRegularity T g)
    (h0 : 0 < t₀) (ht : t₀ ≤ T) : SoftRegularity t₀ (sdyRevG t₀ g) where
  joint_contDiff := sdy_rev_joint hg.joint_contDiff h0 ht
  slice_contDiff := fun t ht' =>
    (hg.slice_contDiff (t₀ - t) (sdy_rev_mem h0 ht ht')).comp sdyFlip_contDiff_top
  rapid_decay := fun j hj k => by
    obtain ⟨C, hC0, hC⟩ := hg.rapid_decay j hj k
    refine ⟨C, hC0, fun t ht' z => ?_⟩
    have e : japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (sdyRevG t₀ g t) z‖ =
        japaneseBracket (sdyFlip z) ^ k * ‖iteratedFDeriv ℝ j (g (t₀ - t)) (sdyFlip z)‖ := by
      rw [sdyFlip_japanese]
      congr 1
      exact LinearIsometryEquiv.norm_iteratedFDeriv_comp_right sdyFlipE (g (t₀ - t)) z j
    rw [e]
    exact hC (t₀ - t) (sdy_rev_mem h0 ht ht') (sdyFlip z)

end RieszChaos.ProofsB
