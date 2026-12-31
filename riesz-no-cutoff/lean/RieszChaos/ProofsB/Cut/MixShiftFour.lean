module
public import RieszChaos.ProofsB.Cut.MixShiftSmall
public import RieszChaos.ProofsB.Cut.MixShiftMarked
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos.N2 Set Filter

theorem cut_mix_shift_four (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα2 : D.α ≤ 2) (hdα : ∀ z ∈ K, (sc z).d ≤ 2-D.α) :
    cut_mix_shift_part D K sc 6 ∧ cut_mix_shift_part D K sc 7 ∧
    cut_mix_shift_part D K sc 9 ∧ cut_mix_shift_part D K sc 10 := by
  obtain ⟨hb,hj,_⟩ := cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα
  have hm₁ := fun j => cut_mix_shift_marked D hsc hm hα2 hdα j (hj j)
  have hm₂ : ∀ slow : Bool, cut_mix_shift_part D K sc (if slow then 10 else 9) := by
    apply cut_mix_shift_small D hsc hm ha hα2 hdα
    intro η hη
    obtain ⟨C,hC,H⟩ := hb η hη
    refine ⟨C,hC,?_⟩
    filter_upwards [H] with N h z hz s hs
    obtain ⟨_,_,_,_,_,_,hd,_⟩ := h z hz s hs
    exact hd
  exact ⟨hm₁ false,hm₁ true,hm₂ false,hm₂ true⟩

end RieszChaos.ProofsB
