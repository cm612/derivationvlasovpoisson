module

public import RieszChaos.ProofsB.VarSup.FrameMajorant
public import RieszChaos.ProofsB.VarSup.FrameGenerator
public import RieszChaos.ProofsB.VarSup.Remainder

/-! # The signed kernel series in the initial frame -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

/-- The kernel series for terms of degree at least two is absolutely
convergent almost everywhere, and its sum is Hilbert–Schmidt. -/
theorem varSup_frame_remainder {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ) (hα : 2 < α ∧ α < 3) :
    ∃ δ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 δ,
      let μ := vlasovMeasure f 0
      let A := varSupGenerator α T f Φ
      (∀ᵐ p ∂μ.prod μ, Summable (fun n => varSupTerm μ A t n p.1 p.2)) ∧
        IsHilbertSchmidtKernel μ (fun x z => ∑' n, varSupTerm μ A t n x z) := by
  let := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨D,hD,hgen⟩ := varSup_generator_bound hf Φ
  obtain ⟨u,hu,hfin⟩ := varSup_frame_majorant hf hΦ hα D hD
  obtain ⟨v,hv,R,_,hrows⟩ := varSup_frame_rows hf hΦ hα
  refine ⟨min u v, ⟨lt_min hu.1 hv.1, (min_le_left _ _).trans hu.2⟩, ?_⟩
  intro t ht
  have htu := ht.2.trans (min_le_left _ _)
  have htv := ht.2.trans (min_le_right _ _)
  refine varSup_remainder (hrows t ⟨ht.1.le,htv⟩) ht.1.le _
    (varSupGenerator_meas hf hΦ ⟨by linarith [hα.1],hα.2⟩) D hD ?_ (hfin t ⟨ht.1,htu⟩)
  intro s hs x z
  have hi : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2,hu.2]⟩
  rw [varSupGenerator_eq hi, abs_neg]
  exact hgen s hi x z

end RieszChaos.ProofsB
