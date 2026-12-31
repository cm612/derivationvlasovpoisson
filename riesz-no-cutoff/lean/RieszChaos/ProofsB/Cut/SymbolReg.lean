module

public import RieszChaos.ProofsB.Cut.SymbolRows
public import RieszChaos.ProofsB.Cut.SymbolMidData
public import RieszChaos.ProofsB.Cut.CoulOuterRows

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

noncomputable def cut_symbol_reg (a : ℝ → Phase → Pos) (χ : ℝ → ℝ)
    (R s : ℝ) (z w : Phase) : ℝ :=
  ⟪a s z - a s w, regularisedKernel 2 χ R (position z-position w)⟫_ℝ

theorem cut_symbol_reg_formula (a : ℝ → Phase → Pos) (χ : ℝ → ℝ)
    {R : ℝ} (hR : 0 < R) (s : ℝ) (z w : Phase) :
    cut_symbol_reg a χ R s z w = (1 - χ (‖position z-position w‖/R))*symbolKernel 2 a s z w := by
  unfold cut_symbol_reg regularisedKernel symbolKernel
  rw [ite_eq_left hR,real_inner_smul_right]

theorem cut_symbol_reg_symm (a : ℝ → Phase → Pos) (χ : ℝ → ℝ)
    {R : ℝ} (hR : 0 < R) (s : ℝ) (z w : Phase) :
    cut_symbol_reg a χ R s z w = cut_symbol_reg a χ R s w z := by
  rw [cut_symbol_reg_formula a χ hR,cut_symbol_reg_formula a χ hR,
    norm_sub_rev,cut_symbol_symm a s z w]

theorem cut_symbol_reg_meas {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (cut_symbol_reg a χ R s)) := by
  have hm := (ha.smooth s hs).continuous.measurable
  exact ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).inner
    ((pr_regKernel_measurable hχ hR).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))

theorem cut_symbol_reg_rows {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    let μ := vlasovMeasure f s
    (∀ z, Integrable (cut_symbol_reg a χ R s z) μ) ∧
    Integrable (Function.uncurry (cut_symbol_reg a χ R s)) (μ.prod μ) := by
  intro μ
  have hm := cut_symbol_reg_meas ha hχ hR hs
  have hb (z w : Phase) : ‖cut_symbol_reg a χ R s z w‖ ≤ ‖symbolKernel 2 a s z w‖ := by
    have hn := div_nonneg (norm_nonneg (position z-position w)) hR.le
    rw [cut_symbol_reg_formula a χ hR,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (hχ.le_one hn))]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ.nonneg hn))
  obtain ⟨hi,hp⟩ := cut_symbol_rows hf ha hs
  refine ⟨fun z => (hi z).mono ?_ (ae_of_all _ (hb z)),hp.mono hm.aestronglyMeasurable
    (ae_of_all _ fun p => hb p.1 p.2)⟩
  exact (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem cut_symbol_center_sub {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K J : Phase → Phase → ℝ}
    (hK : ∀ z w, K z w = K w z) (hJ : ∀ z w, J z w = J w z)
    (hi : (∀ z, Integrable (K z) μ) ∧ Integrable (Function.uncurry K) (μ.prod μ))
    (hj : (∀ z, Integrable (J z) μ) ∧ Integrable (Function.uncurry J) (μ.prod μ))
    (z w : Phase) :
    separatelyCentredKernel μ (fun x y => K x y - J x y) z w =
      separatelyCentredKernel μ K z w - separatelyCentredKernel μ J z w := by
  have hrow (x : Phase) : (∫ y, K x y - J x y ∂μ) = (∫ y, K x y ∂μ) - ∫ y, J x y ∂μ :=
    integral_sub (hi.1 x) (hj.1 x)
  have hc : Integrable (fun x => K x w) μ := (hi.1 w).congr (ae_of_all _ (hK w))
  have hd : Integrable (fun x => J x w) μ := (hj.1 w).congr (ae_of_all _ (hJ w))
  have hl : Integrable (fun x => ∫ y, K x y ∂μ) μ := hi.2.integral_prod_left
  have hr : Integrable (fun x => ∫ y, J x y ∂μ) μ := hj.2.integral_prod_left
  unfold separatelyCentredKernel
  simp only [hrow,integral_sub hc hd,integral_sub hl hr]
  ring

end RieszChaos.ProofsB
