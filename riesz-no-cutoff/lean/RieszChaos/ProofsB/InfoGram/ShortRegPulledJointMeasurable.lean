module

public import RieszChaos.ProofsB.ECM1SoftOps

/-! # Joint measurability of the actual short-strip pulled-back kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- The exact singular kernel is jointly measurable after restriction
to the actual time strip. The clamped extension is used only as a
measurability device, not as a solution outside the strip. -/
theorem infoGram_short_reg_pulled_joint_measurable {T : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hf : SoftProfileCoulomb T f) (H : SoftVlasovFrameFields T f Φ)
    (hT : 0<T) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {d t : ℝ} (hd : 0<d) (ht : t≤T) :
    Measurable (fun p : ℝ×(Phase×Phase) =>
      (Ioc (0:ℝ) t).indicator (fun s=>regularisedPulledBackKernel 2 χ d f Φ s p.2.1 p.2.2) p.1) := by
  let S := ℝ×(Phase×Phase)
  let c (s : ℝ) : ℝ := Set.projIcc 0 T hT.le s
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcI (s : ℝ) : c s∈softTimeInterval T := (Set.projIcc 0 T hT.le s).2
  let L (p : S) := (c p.1,Φ (c p.1) 0 p.2.1)
  let R (p : S) := Φ (c p.1) 0 p.2.2
  have hL₁ : Continuous (fun p : S=>Φ (c p.1) 0 p.2.1) :=
    H.contDiffOn.continuousOn.comp_continuous
      ((hc.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
      (fun p=>⟨hcI p.1,mem_univ _⟩)
  have hL : Continuous L := (hc.comp continuous_fst).prodMk hL₁
  have hR : Continuous R :=
    H.contDiffOn.continuousOn.comp_continuous
      ((hc.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
      (fun p=>⟨hcI p.1,mem_univ _⟩)
  have hLmap : ∀ p : S,L p∈softTimeInterval T ×ˢ (univ : Set Phase) :=
    fun p=>⟨hcI p.1,mem_univ _⟩
  have hψ : Continuous (fun p : S=>velocityScore f (L p).1 (L p).2) :=
    (soft_velocityScore_continuousOn hf hT).comp_continuous hL hLmap
  have hE : Continuous (fun p : S=>regularisedRieszField 2 χ d f (L p).1 (L p).2.1) :=
    (ecm1_regField_continuousOn hf hT hχ hd).comp_continuous
      ((continuous_fst.comp hL).prodMk (continuous_fst.comp hL₁))
      (fun p=>⟨hcI p.1,mem_univ _⟩)
  have hK : Measurable (fun p : S=>regularisedKernel 2 χ d ((L p).2.1-(R p).1)) :=
    (RieszChaos.Proofs.pr_regKernel_continuous (by norm_num [IsRieszExponent]) hχ hd).measurable.comp
      (((continuous_fst.comp hL₁).sub (continuous_fst.comp hR)).measurable)
  let A (p : S) := regularisedPulledBackKernel 2 χ d f Φ (c p.1) p.2.1 p.2.2
  have hA : Measurable A := hψ.measurable.inner (hK.sub hE.measurable)
  have hI : MeasurableSet {p : S | p.1∈Ioc (0:ℝ) t} := measurableSet_Ioc.preimage measurable_fst
  have hEq : (fun p : S=>
      (Ioc (0:ℝ) t).indicator (fun s=>regularisedPulledBackKernel 2 χ d f Φ s p.2.1 p.2.2) p.1) =
      {p : S | p.1∈Ioc (0:ℝ) t}.indicator A := by
    funext p
    by_cases hp : p.1∈Ioc (0:ℝ) t
    · rw [indicator_of_mem hp,indicator_of_mem (show p∈{p : S | p.1∈Ioc (0:ℝ) t} from hp)]
      unfold A c
      rw [projIcc_of_mem hT.le ⟨hp.1.le,hp.2.trans ht⟩]
    · rw [indicator_of_notMem hp,indicator_of_notMem (show p∉{p : S | p.1∈Ioc (0:ℝ) t} from hp)]
  rw [hEq]
  exact hA.indicator hI

end RieszChaos.ProofsB
