module
public import RieszChaos.ProofsB.Cut.SymRegPrimitiveBound
public import RieszChaos.ProofsB.Cut.SymRegSeparate
public import RieszChaos.ProofsB.Cut.SymRegPrimitiveRowCore
@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

theorem cut_sym_p_fixed (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) (N : ℕ)
    {r l s : ℝ} (hr : 0 < r) (hl : 0 < l) (hl1 : l ≤ 1) (hs : s ∈ Icc 0 D.T) :
    let μ := vlasovMeasure D.g s
    let p := cut_sym_p D R N r l s
    (∃ B ≥ 0, cut_nine_primitive μ p B B) ∧ IsSeparatelyCentred μ p := by
  intro μ p
  let _ : IsProbabilityMeasure μ := h.base.isProbabilityMeasure_vlasovMeasure h.frame
    (profileTimeInterval_subset hs)
  obtain ⟨hd,hm,hgm,B,hB,HB⟩ := cut_sym_p_bound D R h N hr hl hs
  have hc := cut_sym_p_center D R h N hr hl (profileTimeInterval_subset hs)
  exact ⟨⟨B,hB,cut_sym_p_rows p hd hm hgm hB HB hc⟩,hc⟩

end RieszChaos.ProofsB
