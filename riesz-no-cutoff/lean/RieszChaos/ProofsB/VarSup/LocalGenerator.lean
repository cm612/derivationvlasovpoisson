module

public import RieszChaos.ProofsB.VarSup.LocalMeas
public import RieszChaos.ProofsB.VarSup.Uniform
public import RieszChaos.ProofsB.VarSup.Integrate

/-! # A local generator bound for uniformly bounded fields and scores -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

private theorem varSup_local_neg_rep {X : Type} [MeasurableSpace X] {μ : Measure X}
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

private theorem varSup_local_slice_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {F : ℝ → X → X → Y} (hF : Measurable (fun p : ℝ × X × X => F p.1 p.2.1 p.2.2))
    (s : ℝ) : Measurable (Function.uncurry (F s)) :=
  hF.comp (measurable_const.prodMk measurable_id)

private theorem varSup_local_row_majorize {X : Type} [MeasurableSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ≥0∞} {α δ s : ℝ} {C R : ℝ≥0∞}
    (h : VarSupRows μ K α δ R) (hs : s ∈ Icc 0 δ) (x : X) :
    (∫⁻ y, C*K s x y ∂μ) ≤ C*R := by
  have hmK : Measurable (K s x) := (varSup_local_slice_meas h.meas s).of_uncurry_left
  rw [lintegral_const_mul _ hmK]
  exact mul_le_mul_right (h.row s hs x) _

private theorem varSup_local_uniform_of_rows {μ : Measure Phase} {K : ℝ → Phase → Phase → ℝ≥0∞}
    {α δ s : ℝ} {C R : ℝ≥0∞} (hC : C < ⊤) (hR : R < ⊤)
    (h : VarSupRows μ K α δ R) (hs : s ∈ Icc 0 δ)
    {G : Phase → Phase → ℝ} (hmG : Measurable (Function.uncurry G))
    (hb : ∀ x y, ‖G x y‖ₑ ≤ C * K s x y) : VarSupUniform μ G (C*R) := by
  refine ⟨hmG, ENNReal.mul_lt_top hC hR,
    fun x => (lintegral_mono (hb x)).trans (varSup_local_row_majorize h hs x), fun y => ?_⟩
  refine (lintegral_mono (g := fun x => C*K s y x) fun x => ?_).trans (varSup_local_row_majorize h hs y)
  change ‖G x y‖ₑ ≤ C * K s y x
  rw [← h.symm s x y]
  exact hb x y

private theorem varSup_local_generator_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (E S : ℝ) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hfield : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖rieszField α f t (position z)‖ ≤ E)
    (hscore : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ S)
    (s : ℝ) (hs : s ∈ profileTimeInterval T) (x y : Phase) :
    ENNReal.ofReal |pulledBackKernel α f Φ s x y| ≤
      ENNReal.ofReal (S*(1+E)) * varSupFrameKernel α T Φ s x y := by
  have hC : 0 ≤ S*(1+E) := mul_nonneg hS (by positivity)
  let u := Φ s 0 x
  let v := Φ s 0 y
  let d := position u - position v
  let A := ‖d‖ ^ (-α)
  have hA : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hK : ‖rieszKernel α d‖ ≤ A := by
    by_cases hd : d = 0
    · rw [hd, rieszKernel_zero, norm_zero]
      exact hA
    · exact (norm_rieszKernel α hd).le
  have habs : |pulledBackKernel α f Φ s x y| ≤ (S*(1+E))*(1+A) := by
    calc
      _ ≤ ‖velocityScore f s u‖ * ‖rieszKernel α d - rieszField α f s (position u)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ S*(A+E) := mul_le_mul (hscore s hs u)
        ((norm_sub_le _ _).trans (add_le_add hK (hfield s hs u))) (norm_nonneg _) hS
      _ ≤ S*((1+E)*(1+A)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hE hA]) hS
      _ = _ := by rw [mul_assoc]
  apply (ENNReal.ofReal_le_ofReal habs).trans_eq
  rw [varSupFrameKernel_eq hs, ENNReal.ofReal_mul hC, ENNReal.ofReal_add zero_le_one hA,
    ENNReal.ofReal_one]
  rfl

set_option linter.unusedVariables false in
theorem varSup_local_generator {α T : ℝ} (hα : 2 < α ∧ α < 3)
    (E S : ℝ) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℝ → Phase → ℝ}
      (hscorec : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 p.2)
        (profileTimeInterval T ×ˢ Set.univ))
      (hfieldc : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
        (profileTimeInterval T ×ˢ Set.univ))
      (D : LinearisedPropagatorData α T f),
      (∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖rieszField α f t (position z)‖ ≤ E) →
      (∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ S) →
      ∀ (A : ℝ → VarSupOp (vlasovMeasure f 0)), (∀ s ∈ profileTimeInterval T, A s = D.Tfam s) →
      ∀ {δ : ℝ} {R : ℝ≥0∞}, δ ∈ Ioc 0 (T + 1) → R < ⊤ →
      VarSupRows (vlasovMeasure f 0) (varSupFrameKernel α T D.Φ) α δ R →
      ∀ s ∈ Icc 0 δ,
        (∀ x z, ENNReal.ofReal |varSupGenerator α T f D.Φ s x z| ≤ C * varSupFrameKernel α T D.Φ s x z) ∧
        VarSupUniform (vlasovMeasure f 0) (varSupGenerator α T f D.Φ s) (C*R) ∧
        RepresentsIntegralOperator (varSupGenerator α T f D.Φ s) (-A s) := by
  let C := ENNReal.ofReal (S*(1+E))
  have hC : C < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨C,hC,?_⟩
  intro f hscorec hfieldc D hfield hscore A heq δ R hδ hR hrows s hs
  have hT : 0 ≤ T + 1 := hδ.1.le.trans hδ.2
  have hi : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans hδ.2⟩
  have hmG := varSup_local_slice_meas (varSup_local_generator_meas hT D.frame hscorec hfieldc) s
  have hb (x z : Phase) : ENNReal.ofReal |varSupGenerator α T f D.Φ s x z| ≤
      C * varSupFrameKernel α T D.Φ s x z := by
    rw [varSupGenerator_eq hi, abs_neg]
    exact varSup_local_generator_bound D.Φ E S hE hS hfield hscore s hi x z
  refine ⟨hb,varSup_local_uniform_of_rows hC hR hrows hs hmG (fun x y => ?_),?_⟩
  · rw [Real.eNorm_eq_ofReal_abs]
    exact hb x y
  · rw [heq s hi]
    exact varSup_local_neg_rep (D.propagator.represents s hi) (varSupGenerator_eq hi)

end RieszChaos.ProofsB
