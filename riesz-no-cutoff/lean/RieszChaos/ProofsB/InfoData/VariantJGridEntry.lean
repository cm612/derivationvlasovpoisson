module
public import RieszChaos.ProofsB.InfoData.VariantJPairing
public import RieszChaos.ProofsB.InfoData.VariantEncounterCount
public import RieszChaos.ProofsB.Dense.ShortCenteredCompression

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- Exact centered bump matrix entries for the actual singular variant,
using its true integrated operator and true kernel, no approximating
cutoff inside the result. -/
theorem w1_variant_J_grid_entry {T t B : ℝ} {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : W1VariantOperatorData T (vlasovMeasure f 0))
    (ht : t∈fixedTimeInterval T) (hB : 0≤B)
    (hcent : ∀ s∈fixedTimeInterval T,IsSeparatelyCentredKernel (vlasovMeasure f 0) (D.K s))
    (hSchur : ∀ s∈fixedTimeInterval T,IsSchurKernel (vlasovMeasure f 0) (D.K s))
    (hrow : ∀ s∈fixedTimeInterval T,∀ z,
      (∫⁻ p,‖D.K s z p‖ₑ ∂(vlasovMeasure f 0))≤ENNReal.ofReal B)
    (hcol : ∀ s∈fixedTimeInterval T,∀ z,
      (∫⁻ p,‖D.K s p z‖ₑ ∂(vlasovMeasure f 0))≤ENNReal.ofReal B)
    (hKm : Measurable (fun p : ℝ×(Phase×Phase)=>D.K p.1 p.2.1 p.2.2))
    (m : ℕ) (a b : Phase) :
    inner ℝ (infoGram_bumpLp (vlasovMeasure f 0) m a)
      (J_t D.Tfam t (infoGram_bumpLp (vlasovMeasure f 0) m b)) = w1_variantEntry f (J_kernel D.K t) m a b := by
  obtain ⟨hJ,hJ',_,_⟩ := w1_variant_operator_centring D ht hcent hSchur
  rw [dense_centered_short_entry _ _ hJ hJ']
  let μ := vlasovMeasure f 0
  have hKm' : AEStronglyMeasurable (fun p : ℝ×(Phase×Phase)=>D.K p.1 p.2.1 p.2.2)
      ((volume.restrict (uIoc 0 t)).prod (μ.prod μ)) := hKm.aestronglyMeasurable
  obtain ⟨ha,Ma,hMa⟩ := tb_sb_props (bumpAt_isSmoothBounded m a)
  obtain ⟨hb,Mb,hMb⟩ := tb_sb_props (bumpAt_isSmoothBounded m b)
  have hI := w1_variant_bK_integrable_time D hSchur ht ht.1
    (C:=ENNReal.ofReal B) ENNReal.ofReal_lt_top hrow hcol hKm' ha hb hMa hMb
  rw [uIoc_of_le ht.1] at hI
  have hPair := w1_variant_J_test_pairing D hSchur ht ht.1 hI
    (G:=denseRawBumpLp μ m a) (K:=denseRawBumpLp μ m b)
    (tb_smooth_coe _) (tb_smooth_coe _)
  rw [hPair]
  unfold w1_variantEntry
  apply integral_congr_ae
  exact ae_of_all _ fun p=>by ring

end RieszChaos.ProofsB
