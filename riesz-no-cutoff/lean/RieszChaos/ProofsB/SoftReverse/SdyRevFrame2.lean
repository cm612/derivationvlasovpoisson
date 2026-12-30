module

public import RieszChaos.ProofsB.SoftReverse.SdyRevFrame

/-! # The reversed kernel frame: measures and regularity of the flow (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdy_mp_flip_map (μ : Measure Phase) : MeasurePreserving sdyFlip (μ.map sdyFlip) μ := by
  refine ⟨sdyFlip_measurable, ?_⟩
  rw [Measure.map_map sdyFlip_measurable sdyFlip_measurable]
  have hid : sdyFlip ∘ sdyFlip = id := funext sdy_flip_flip
  rw [hid, Measure.map_id]

lemma sdy_mp_flip_map' (μ : Measure Phase) : MeasurePreserving sdyFlip μ (μ.map sdyFlip) :=
  ⟨sdyFlip_measurable, rfl⟩

lemma sdy_rev_pushes {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    ∀ t ∈ softTimeInterval t₀, MeasurePreserving (sdyRevΦ t₀ Φ t 0)
      (vlasovMeasure (sdyRevG t₀ g) 0) (vlasovMeasure (sdyRevG t₀ g) t) := by
  intro t ht'
  have hτ : t₀ - t ∈ softTimeInterval T := sdy_rev_mem h0 ht ht'
  have hT0 : t₀ ∈ softTimeInterval T := sdy_rev_mem_t0 h0 ht
  have hz0 := sdy_rev_mem_zero h0 ht
  have B : MeasurePreserving (Φ (t₀ - t) t₀) (vlasovMeasure g t₀) (vlasovMeasure g (t₀ - t)) := by
    have hc := (hframe.pushes_measure (t₀ - t) hτ).comp (hframe.pushes_measure_backward t₀ hT0)
    have e : (Φ (t₀ - t) 0 ∘ Φ 0 t₀) = Φ (t₀ - t) t₀ :=
      funext fun w => (sdy_flow_eq_zero hframe hτ hT0 hz0 w).symm
    rw [e] at hc
    exact hc
  have key := ((sdy_mp_flip_map' (vlasovMeasure g (t₀ - t))).comp B).comp
    (sdy_mp_flip_map (vlasovMeasure g t₀))
  rw [sdy_vlasovMeasure_rev, sdy_vlasovMeasure_rev, sub_zero]
  have hfun : sdyRevΦ t₀ Φ t 0 = (fun z => sdyFlip (Φ (t₀ - t) t₀ (sdyFlip z))) := by
    funext z
    simp [sdyRevΦ]
  rw [hfun]
  exact key

lemma sdy_rev_pushes_backward {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    ∀ t ∈ softTimeInterval t₀, MeasurePreserving (sdyRevΦ t₀ Φ 0 t)
      (vlasovMeasure (sdyRevG t₀ g) t) (vlasovMeasure (sdyRevG t₀ g) 0) := by
  intro t ht'
  have hτ : t₀ - t ∈ softTimeInterval T := sdy_rev_mem h0 ht ht'
  have hT0 : t₀ ∈ softTimeInterval T := sdy_rev_mem_t0 h0 ht
  have hz0 := sdy_rev_mem_zero h0 ht
  have hc := (hframe.pushes_measure t₀ hT0).comp
    (hframe.pushes_measure_backward (t₀ - t) hτ)
  have e : (Φ t₀ 0 ∘ Φ 0 (t₀ - t)) = Φ t₀ (t₀ - t) :=
    funext fun w => (sdy_flow_eq_zero hframe hT0 hτ hz0 w).symm
  rw [e] at hc
  have key := ((sdy_mp_flip_map' (vlasovMeasure g t₀)).comp hc).comp
    (sdy_mp_flip_map (vlasovMeasure g (t₀ - t)))
  rw [sdy_vlasovMeasure_rev, sdy_vlasovMeasure_rev, sub_zero]
  have hfun : sdyRevΦ t₀ Φ 0 t = (fun z => sdyFlip (Φ t₀ (t₀ - t) (sdyFlip z))) := by
    funext z
    simp [sdyRevΦ]
  rw [hfun]
  exact key

lemma sdy_rev_contDiffOn_fwd {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => sdyRevΦ t₀ Φ p.1 0 p.2)
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) := by
  have hA : ContDiffOn ℝ 1 (fun q : ℝ × Phase => Φ q.1 0 q.2)
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) := hframe.contDiffOn
  have hB : ContDiffOn ℝ 1 (fun q : ℝ × Phase => Φ 0 q.1 q.2)
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) := hframe.contDiffOn_backward
  have hT0 := sdy_rev_mem_t0 h0 ht
  have hz0 := sdy_rev_mem_zero h0 ht
  have hκ : ContDiffOn ℝ 1 (fun p : ℝ × Phase => ((t₀, sdyFlip p.2) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) :=
    contDiffOn_const.prodMk (sdyFlip_contDiff.comp contDiff_snd).contDiffOn
  have hκm : MapsTo (fun p : ℝ × Phase => ((t₀, sdyFlip p.2) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase))
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    fun _ _ => ⟨hT0, trivial⟩
  have hB' : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 t₀ (sdyFlip p.2))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) := hB.comp hκ hκm
  have hι : ContDiffOn ℝ 1 (fun p : ℝ × Phase => ((t₀ - p.1, Φ 0 t₀ (sdyFlip p.2)) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) :=
    ((contDiff_const.sub contDiff_fst).contDiffOn).prodMk hB'
  have hιm : MapsTo (fun p : ℝ × Phase => ((t₀ - p.1, Φ 0 t₀ (sdyFlip p.2)) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase))
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    fun p hp => ⟨sdy_rev_mem h0 ht hp.1, trivial⟩
  have hF := sdyFlip_contDiff.comp_contDiffOn (hA.comp hι hιm)
  refine hF.congr ?_
  intro p hp
  show sdyFlip (Φ (t₀ - p.1) (t₀ - 0) (sdyFlip p.2)) =
    sdyFlip (Φ (t₀ - p.1) 0 (Φ 0 t₀ (sdyFlip p.2)))
  rw [sub_zero, sdy_flow_eq_zero hframe (sdy_rev_mem h0 ht hp.1) hT0 hz0 (sdyFlip p.2)]

lemma sdy_rev_contDiffOn_bwd {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => sdyRevΦ t₀ Φ 0 p.1 p.2)
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) := by
  have hA : ContDiffOn ℝ 1 (fun q : ℝ × Phase => Φ q.1 0 q.2)
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) := hframe.contDiffOn
  have hB : ContDiffOn ℝ 1 (fun q : ℝ × Phase => Φ 0 q.1 q.2)
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) := hframe.contDiffOn_backward
  have hT0 := sdy_rev_mem_t0 h0 ht
  have hz0 := sdy_rev_mem_zero h0 ht
  have hι : ContDiffOn ℝ 1 (fun p : ℝ × Phase => ((t₀ - p.1, sdyFlip p.2) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) :=
    ((contDiff_const.sub contDiff_fst).contDiffOn).prodMk
      (sdyFlip_contDiff.comp contDiff_snd).contDiffOn
  have hιm : MapsTo (fun p : ℝ × Phase => ((t₀ - p.1, sdyFlip p.2) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase))
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    fun p hp => ⟨sdy_rev_mem h0 ht hp.1, trivial⟩
  have hB' : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 (t₀ - p.1) (sdyFlip p.2))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) := hB.comp hι hιm
  have hκ : ContDiffOn ℝ 1 (fun p : ℝ × Phase => ((t₀, Φ 0 (t₀ - p.1) (sdyFlip p.2)) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase)) :=
    contDiffOn_const.prodMk hB'
  have hκm : MapsTo (fun p : ℝ × Phase => ((t₀, Φ 0 (t₀ - p.1) (sdyFlip p.2)) : ℝ × Phase))
      (softTimeInterval t₀ ×ˢ (Set.univ : Set Phase))
      (softTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    fun _ _ => ⟨hT0, trivial⟩
  have hF := sdyFlip_contDiff.comp_contDiffOn (hA.comp hκ hκm)
  refine hF.congr ?_
  intro p hp
  show sdyFlip (Φ (t₀ - 0) (t₀ - p.1) (sdyFlip p.2)) =
    sdyFlip (Φ t₀ 0 (Φ 0 (t₀ - p.1) (sdyFlip p.2)))
  rw [sub_zero, sdy_flow_eq_zero hframe hT0 (sdy_rev_mem h0 ht hp.1) hz0 (sdyFlip p.2)]

/-- **The reversed kernel frame.** -/
theorem sdy_rev_frame {K : Pos → Pos} {T t₀ : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    sun_KernelSoftVlasovFrameOn K t₀ (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) where
  identity := sdy_rev_identity hframe h0 ht
  composition := sdy_rev_composition hframe h0 ht
  contDiffOn := sdy_rev_contDiffOn_fwd hframe h0 ht
  contDiffOn_backward := sdy_rev_contDiffOn_bwd hframe h0 ht
  deriv := sdy_rev_deriv hframe h0 ht
  pushes_measure := sdy_rev_pushes hframe h0 ht
  pushes_measure_backward := sdy_rev_pushes_backward hframe h0 ht

end RieszChaos.ProofsB
