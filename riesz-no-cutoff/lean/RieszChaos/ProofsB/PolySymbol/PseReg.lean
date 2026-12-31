module

public import RieszChaos.ProofsB.Cut.SymbolReg
public import RieszChaos.ProofsB.PolySymbol.PseRows

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs

theorem pse_symbol_reg_meas {a : ℝ → Phase → Pos} {s : ℝ} (ha : Measurable (a s))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Measurable (Function.uncurry (cut_symbol_reg a χ R s)) := by
  exact ((ha.comp measurable_fst).sub (ha.comp measurable_snd)).inner
    ((pr_regKernel_measurable hχ hR).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

theorem pse_symbol_reg_rows (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N)
    {a : ℝ → Phase → Pos} {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ t ∈ profileTimeInterval D.T, Measurable (a t))
    (hSym : ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖a t z - a t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : s ∈ profileTimeInterval D.T) :
    let μ := vlasovMeasure (D.F N) s
    (∀ z, Integrable (cut_symbol_reg a χ R s z) μ) ∧
    Integrable (Function.uncurry (cut_symbol_reg a χ R s)) (μ.prod μ) := by
  intro μ
  have hm := pse_symbol_reg_meas (ha s hs) hχ hR
  have hb (z w : Phase) : ‖cut_symbol_reg a χ R s z w‖ ≤ ‖symbolKernel 2 a s z w‖ := by
    have hn := div_nonneg (norm_nonneg (position z-position w)) hR.le
    rw [cut_symbol_reg_formula a χ hR,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (hχ.le_one hn))]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ.nonneg hn))
  obtain ⟨hi,hp⟩ := pse_symbol_rows D hmix hN hM ha hSym hs
  refine ⟨fun z => (hi z).mono ?_ (ae_of_all _ (hb z)),hp.mono hm.aestronglyMeasurable
    (ae_of_all _ fun p => hb p.1 p.2)⟩
  exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

#print axioms pse_symbol_reg_meas
#print axioms pse_symbol_reg_rows

end RieszChaos.ProofsB
