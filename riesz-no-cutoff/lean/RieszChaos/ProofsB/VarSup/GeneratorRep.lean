module

public import RieszChaos.ProofsB.VarSup.FrameRemainder
public import RieszChaos.ProofsB.VarSup.Uniform
public import RieszChaos.ProofsB.VarSup.Integrate

/-! # Uniform Schur bounds and representation for the signed generator -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

private theorem varSup_neg_rep {X : Type} [MeasurableSpace X] {μ : Measure X}
    {K G : X → X → ℝ} {B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hB : RepresentsIntegralOperator K B) (he : ∀ x y, G x y = -K x y) :
    RepresentsIntegralOperator G (-B) := by
  intro a
  filter_upwards [hB a, Lp.coeFn_neg (B a)] with x hx hn
  have hnegApp : (-B) a = -(B a) := rfl
  rw [hnegApp, hn]
  change -((B a : X → ℝ) x) = _
  rw [hx]
  simp only [he, neg_mul, integral_neg]

private theorem varSup_slice_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {F : ℝ → X → X → Y} (hF : Measurable (fun p : ℝ × X × X => F p.1 p.2.1 p.2.2))
    (s : ℝ) : Measurable (Function.uncurry (F s)) :=
  hF.comp (measurable_const.prodMk measurable_id)

private theorem varSup_row_majorize {X : Type} [MeasurableSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ≥0∞} {α δ s : ℝ} {C R : ℝ≥0∞}
    (h : VarSupRows μ K α δ R) (hs : s ∈ Icc 0 δ) (x : X) :
    (∫⁻ y, C*K s x y ∂μ) ≤ C*R := by
  have hmK : Measurable (K s x) := (varSup_slice_meas h.meas s).of_uncurry_left
  rw [lintegral_const_mul _ hmK]
  exact mul_le_mul_right (h.row s hs x) _

private theorem varSup_uniform_of_rows {μ : Measure Phase} {K : ℝ → Phase → Phase → ℝ≥0∞}
    {α δ s : ℝ} {C R : ℝ≥0∞} (hC : C < ⊤) (hR : R < ⊤)
    (h : VarSupRows μ K α δ R) (hs : s ∈ Icc 0 δ)
    {G : Phase → Phase → ℝ} (hmG : Measurable (Function.uncurry G))
    (hb : ∀ x y, ‖G x y‖ₑ ≤ C * K s x y) : VarSupUniform μ G (C*R) := by
  refine ⟨hmG, ENNReal.mul_lt_top hC hR,
    fun x => (lintegral_mono (hb x)).trans (varSup_row_majorize h hs x), fun y => ?_⟩
  refine (lintegral_mono (g := fun x => C*K s y x) fun x => ?_).trans (varSup_row_majorize h hs y)
  change ‖G x y‖ₑ ≤ C * K s y x
  rw [← h.symm s x y]
  exact hb x y

theorem varSup_generator_rep {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedPropagatorData α T f) (hα : 2 < α ∧ α < 3)
    (A : ℝ → VarSupOp (vlasovMeasure f 0))
    (heq : ∀ s ∈ profileTimeInterval T, A s = D.Tfam s) :
    ∃ δ ∈ Ioc 0 T, ∃ R : ℝ≥0∞, ∀ s ∈ Icc 0 δ,
      VarSupUniform (vlasovMeasure f 0) (varSupGenerator α T f D.Φ s) R ∧
        RepresentsIntegralOperator (varSupGenerator α T f D.Φ s) (-A s) := by
  obtain ⟨C, hC, hbound⟩ := varSup_generator_bound hf D.Φ
  obtain ⟨δ, hδ, R, hR, hrows⟩ := varSup_frame_rows hf D.frame hα
  have hδrows := hrows δ ⟨hδ.1.le, le_rfl⟩
  have hm := varSupGenerator_meas hf D.frame ⟨by linarith [hα.1], hα.2⟩
  refine ⟨δ, hδ, C*R, ?_⟩
  intro s hs
  have hi : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2,hδ.2]⟩
  have hmG := varSup_slice_meas hm s
  refine ⟨varSup_uniform_of_rows hC hR hδrows hs hmG (fun x y => ?_), ?_⟩
  · rw [Real.eNorm_eq_ofReal_abs, varSupGenerator_eq hi, abs_neg]
    exact hbound s hi x y
  · rw [heq s hi]
    exact varSup_neg_rep (D.propagator.represents s hi) (varSupGenerator_eq hi)

end RieszChaos.ProofsB
