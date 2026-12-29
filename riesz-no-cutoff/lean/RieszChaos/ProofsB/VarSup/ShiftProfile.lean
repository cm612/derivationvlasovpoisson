module

public import RieszChaos.Proofs.VlasovFrame

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

private theorem varSup_shift_profile_mem {s T u : ℝ} (hs : 0 ≤ s)
    (hu : u ∈ profileTimeInterval (T - s)) : s + u ∈ profileTimeInterval T :=
  ⟨add_nonneg hs hu.1, by linarith [hu.2]⟩

private theorem varSup_shift_boundedLipschitz {s T : ℝ} (hs : 0 ≤ s)
    {g : ℝ → Phase → Pos} (hg : UniformBoundedLipschitz T g) :
    UniformBoundedLipschitz (T - s) (fun u => g (s + u)) := by
  obtain ⟨C, hC, hbound⟩ := hg.bounded
  obtain ⟨L, hL, hlip⟩ := hg.lipschitz
  exact ⟨⟨C, hC, fun _ hu => hbound _ (varSup_shift_profile_mem hs hu)⟩,
    ⟨L, hL, fun _ hu => hlip _ (varSup_shift_profile_mem hs hu)⟩⟩

/-- Translating the initial time of a base profile preserves its hypotheses
on the remaining time interval. -/
theorem varSup_shift_profile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (ha : IsRieszExponent α) (hf : BaseProfile α T f) {s : ℝ} (hs : s ∈ Ico 0 T) :
    BaseProfile α (T - s) (fun u => f (s + u)) := by
  let I := profileTimeInterval T ×ˢ (univ : Set Phase)
  let J := profileTimeInterval (T - s) ×ˢ (univ : Set Phase)
  let F (p : ℝ × Phase) := f p.1 p.2
  let τ (p : ℝ × Phase) := (s + p.1, p.2)
  have hτmap : MapsTo τ J I := fun _ hp => ⟨varSup_shift_profile_mem hs.1 hp.1, hp.2⟩
  have hτc : ContDiff ℝ 1 τ := by unfold τ; fun_prop
  have hτd (p : ℝ × Phase) : HasFDerivAt τ (ContinuousLinearMap.id ℝ (ℝ × Phase)) p := by
    have htranslate : τ = fun q => q + ((s, 0) : ℝ × Phase) := by
      funext q
      exact Prod.ext (add_comm s q.1) (add_zero q.2).symm
    rw [htranslate]
    exact (hasFDerivAt_id (𝕜 := ℝ) p).add_const ((s, 0) : ℝ × Phase)
  have hJ : UniqueDiffOn ℝ J :=
    (uniqueDiffOn_Icc (show (0 : ℝ) < T - s + 1 by linarith [hs.2])).prod uniqueDiffOn_univ
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hmass : (∫ z : Phase, f s z) = 1 := by
    obtain ⟨Φ, hΦ⟩ := Proofs.exists_vlasovFrame_proof hf.toC2 ha
    have hm := (hf.isProbabilityMeasure_vlasovMeasure hΦ hsI).measure_univ
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z => (hf.positive s hsI z).le)
      (hf.classical.integrable s hsI).aestronglyMeasurable, hm, ENNReal.toReal_one]
  refine ⟨sub_pos.mpr hs.2, fun _ hu => hf.positive _ (varSup_shift_profile_mem hs.1 hu),
    ?_, ?_, varSup_shift_boundedLipschitz hs.1 hf.field_boundedLipschitz,
    varSup_shift_boundedLipschitz hs.1 hf.score_boundedLipschitz, ?_⟩
  · refine ⟨hf.classical.contDiffOn.comp hτc.contDiffOn hτmap,
      fun _ hu => hf.classical.integrable _ (varSup_shift_profile_mem hs.1 hu),
      fun _ hu => hf.classical.spatialDensity_integrable _ (varSup_shift_profile_mem hs.1 hu),
      fun _ hu => hf.classical.field_integrable _ (varSup_shift_profile_mem hs.1 hu), ?_⟩
    intro u hu z
    have hp : (u, z) ∈ J := ⟨hu, mem_univ _⟩
    have hd : DifferentiableWithinAt ℝ F I (τ (u,z)) :=
      hf.classical.contDiffOn.differentiableOn (by norm_num) _ (hτmap hp)
    have hc := hd.hasFDerivWithinAt.comp (u,z) (hτd (u,z)).hasFDerivWithinAt hτmap
    have he := hc.fderivWithin (hJ (u,z) hp)
    change fderivWithin ℝ (F ∘ τ) J (u,z)
      (1, (velocity z, rieszField α f (s+u) (position z))) = 0
    rw [he, ContinuousLinearMap.comp_id]
    exact hf.classical.equation _ (varSup_shift_profile_mem hs.1 hu) z
  · refine ⟨fun _ hu => hf.schwartz.contDiff _ (varSup_shift_profile_mem hs.1 hu), ?_⟩
    intro n k
    obtain ⟨C, hC, hbound⟩ := hf.schwartz.bound n k
    exact ⟨C, hC, fun _ hu => hbound _ (varSup_shift_profile_mem hs.1 hu)⟩
  · simpa only [add_zero] using hmass

/-- The additional logarithmic derivative bounds also persist after
translation of the initial time. -/
theorem varSup_shift_strong {α T : ℝ} {f : ℝ → Phase → ℝ}
    (ha : IsRieszExponent α) (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ Ico 0 T) :
    StrongProfile α (T - s) (fun u => f (s + u)) := by
  refine ⟨varSup_shift_profile ha hf.toBaseProfile hs, ⟨?_⟩⟩
  intro n hn
  obtain ⟨C, hC, hbound⟩ := hf.strong_log_derivatives.bound n hn
  exact ⟨C, hC, fun _ hu => hbound _ (varSup_shift_profile_mem hs.1 hu)⟩

end RieszChaos.ProofsB
