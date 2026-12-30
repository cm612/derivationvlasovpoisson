module

public import RieszChaos.ProofsB.InfoGram.ShortJTestPairing
public import RieszChaos.ProofsB.InfoGram.ShortJTimeIntegrable
public import RieszChaos.ProofsB.InfoGram.ShortPulledJointMeasurable
public import RieszChaos.ProofsB.InfoGram.ShortRemainderCentring
public import RieszChaos.ProofsB.Dense.ShortCenteredCompression

/-! # Exact raw and centered J entries on the actual short grid -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- Centering leaves the exact finite-grid kernel matrix unchanged on
the actual physical strip. Uniform Schur constants and joint
measurability are supplied by the short-frame generator estimates. -/
theorem infoGram_short_J_grid_entry {T t B : ℝ} {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hf : SoftProfileCoulomb T f) (hT : 0<T)
    (D : LinearisedPropagatorData 2 (T-1) f) (H : SoftVlasovFrameFields T f D.Φ)
    (ht : t∈softTimeInterval T) (hB : 0≤B)
    (hrow : ∀ s∈softTimeInterval T,∀ z,
      (∫⁻ p,‖pulledBackKernel 2 f D.Φ s z p‖ₑ ∂(vlasovMeasure f 0))≤ENNReal.ofReal B)
    (hcol : ∀ s∈softTimeInterval T,∀ z,
      (∫⁻ p,‖pulledBackKernel 2 f D.Φ s p z‖ₑ ∂(vlasovMeasure f 0))≤ENNReal.ofReal B)
    (m : ℕ) (a b : Phase) :
    inner ℝ (infoGram_bumpLp (vlasovMeasure f 0) m a)
      (J_t D.Tfam t (infoGram_bumpLp (vlasovMeasure f 0) m b)) = tbEntry D m t a b := by
  have he : profileTimeInterval (T-1)=softTimeInterval T := by
    unfold profileTimeInterval softTimeInterval
    rw [sub_add_cancel]
  have ht' : t∈profileTimeInterval (T-1) := he.symm ▸ ht
  obtain ⟨hJ,hJ',_,_⟩ := infoGram_short_remainder_centring D ht'
  rw [dense_centered_short_entry _ _ hJ hJ']
  let μ := vlasovMeasure f 0
  let ν := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hK := infoGram_short_pulled_joint_measurable hf H hT ht.2
  have hAE : ∀ᵐ p : ℝ×(Phase×Phase) ∂(ν.prod (μ.prod μ)),p.1∈Ioc (0:ℝ) t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hKm : AEStronglyMeasurable (fun p : ℝ×(Phase×Phase)=>
      pulledBackKernel 2 f D.Φ p.1 p.2.1 p.2.2) (ν.prod (μ.prod μ)) :=
    hK.aestronglyMeasurable.congr
      (hAE.mono fun p hp=>indicator_of_mem hp _)
  have hKm' : AEStronglyMeasurable (fun p : ℝ×(Phase×Phase)=>
      pulledBackKernel 2 f D.Φ p.1 p.2.1 p.2.2)
      ((volume.restrict (uIoc 0 t)).prod (μ.prod μ)) := by
    rwa [uIoc_of_le ht.1]
  obtain ⟨ha,Ma,hMa⟩ := tb_sb_props (bumpAt_isSmoothBounded m a)
  obtain ⟨hb,Mb,hMb⟩ := tb_sb_props (bumpAt_isSmoothBounded m b)
  have hI := infoGram_short_bK_integrable_time D ht' ht.1
    (C:=ENNReal.ofReal B) ENNReal.ofReal_lt_top
    (fun s hs=>hrow s (he ▸ hs)) (fun s hs=>hcol s (he ▸ hs)) hKm' ha hb hMa hMb
  rw [uIoc_of_le ht.1] at hI
  have hPair := infoGram_short_J_test_pairing D ht' ht.1 hI
    (G:=denseRawBumpLp μ m a) (K:=denseRawBumpLp μ m b)
    (tb_smooth_coe _) (tb_smooth_coe _)
  rw [hPair]
  unfold tbEntry
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p=>by ring

end RieszChaos.ProofsB
