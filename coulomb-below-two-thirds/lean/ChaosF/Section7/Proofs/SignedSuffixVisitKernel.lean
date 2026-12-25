module

public import ChaosF.Section7.Proofs.SignedSpatialHitMeas
public import ChaosF.Section7.Proofs.SignedActualTupleKernels

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

/-- The measurable actual suffix hit, with the speed box imposed
on its two endpoints. The fast criterion may be dropped for a positive
test, while still retaining the correct suffix support. -/
noncomputable def signedSuffixVisitKernel (F : Pred) {N : ℕ} (L : Restart N)
    (A : ℝ) (x y : Phase) : ℝ :=
  if ‖x.2‖ ≤ logScale N^2 ∧ ‖y.2‖ ≤ logScale N^2 ∧
    (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a x).1-(F.E.φ t L.I.a y).1‖ ≤ A*scRf N)
  then 1 else 0

theorem signed_suffix_visit_kernel_meas {F : Pred} {N : ℕ} (L : Restart N) (A pad : ℝ)
    (hφ : ReferenceFlow F.E.T pad F.E.f F.E.φ)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hle : L.I.b ≤ L.T')
    (hW : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad) :
    Measurable (Function.uncurry (signedSuffixVisitKernel F L A)) := by
  have hHit := signed_spatial_hit_closed hφ ha hle hW (r:=A*scRf N)
  exact Measurable.ite
    ((measurableSet_le measurable_fst.snd.norm measurable_const).inter
      ((measurableSet_le measurable_snd.snd.norm measurable_const).inter hHit.measurableSet))
    measurable_const measurable_const

theorem signed_suffix_visit_kernel_le {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad/2) (hw : Icc L.I.b L.T' ⊆ Icc F.α F.θ)
    (hA : 0 ≤ A) (x y : Phase) :
    signedSuffixVisitKernel F L A x y ≤ coarseSlow F N L.I.a A Cf x y := by
  unfold signedSuffixVisitKernel
  split_ifs with hv
  · obtain ⟨hx,hy,t,ht,hHit⟩ := hv
    obtain ⟨hR,_,_,_,_,_,_,_,_,_,_,hlog,_⟩ := coarse_scale_bounds N h.two
    have hU : 0 < logScale N^2 := by positivity
    have hr : 0 < (A+1)*scRf N := by positivity
    have hc : coarseEncounter F N L.I.a ((A+1)*scRf N) (logScale N^2) Cf x y := by
      apply coarseEncounter_of_visit L.I.a ((A+1)*scRf N) (logScale N^2) P Bs T pad Cf cf h hpad hr hU x y hx hy
      have ht' := hw ht
      refine ⟨t,⟨ht'.1,by linarith [ht'.2,h.ok.length]⟩,
        hHit.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)⟩
    simp [coarseSlow,hc]
  · exact (signed_edge_kernel_cap F L A Cf .visit x y).1

end ChaosF.S7
