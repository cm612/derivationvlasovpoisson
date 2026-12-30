module

public import RieszChaos.ProofsB.InfoGram.OscillatoryStableOn
public import RieszChaos.ProofsB.Dense.UniformShortFrame
public import RieszChaos.ProofsB.SoftBetaContinuity

/-! # The local oscillatory frame follows from the genuine short Coulomb characteristics -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

theorem fixed_oscillatory_soft_frame {T M : ℝ} {f : ℝ→Phase→ℝ}
    (hT : 0<T) (hf : SoftProfileCoulomb T f)
    (D : LinearisedPropagatorData 2 (T-1) f)
    (hC : Continuous (fun q : (ℝ×ℝ)×Phase=>D.Φ q.1.1 q.1.2 q.2))
    (hM : ∀ t∈softTimeInterval T,∀ z z' : Phase,dist (D.Φ t 0 z) (D.Φ t 0 z')≤M*dist z z') :
    OscillatoryFrameOn D M := by
  have e : profileTimeInterval (T-1)=softTimeInterval T := by
    unfold profileTimeInterval softTimeInterval
    rw [sub_add_cancel]
  have h0 : (0:ℝ)∈profileTimeInterval (T-1) := by rw [e]; exact ⟨le_rfl,hT.le⟩
  have hFlow z : Continuous (fun s : ℝ=>D.Φ s 0 z) :=
    hC.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hPair z : Continuous (fun s : ℝ=>(s,D.Φ s 0 z)) := continuous_id.prodMk (hFlow z)
  have hScore z : ContinuousOn (fun s=>velocityScore f s (D.Φ s 0 z)) (softTimeInterval T) :=
    (soft_velocityScore_continuousOn hf hT).comp (hPair z).continuousOn (fun _ hs=>⟨hs,mem_univ _⟩)
  have hField z : ContinuousOn (fun s=>rieszField 2 f s ((D.Φ s 0 z).1)) (softTimeInterval T) :=
    (soft_rieszField_continuousOn hf).comp
      (continuous_id.prodMk ((hFlow z).fst)).continuousOn (fun _ hs=>⟨hs,mem_univ _⟩)
  refine ⟨fun t ht=>hM t (e ▸ ht),?_,?_,?_,?_⟩
  · intro t ht z u hu
    have hsub : Icc 0 t ⊆ profileTimeInterval (T-1) := by
      rw [e] at ht ⊢
      exact Icc_subset_Icc_right ht.2
    exact (D.frame.characteristics.deriv u (hsub hu) 0 h0 z).mono hsub
  · intro t ht z
    rw [e] at ht
    exact (hScore z).mono (Icc_subset_Icc_right ht.2)
  · intro t ht z
    rw [e] at ht
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact ((hScore z).inner (hField z)).mono (Icc_subset_Icc_right ht.2)
  · intro t ht
    rw [e] at ht
    exact (hf.regularity.slice_contDiff t ht).continuous.measurable

end RieszChaos.ProofsB
