module
public import RieszChaos.ProofsB.InfoData.VariantLinearisedKernel
public import RieszChaos.ProofsB.InfoData.VariantWeightedKernel
public import RieszChaos.ProofsB.InfoData.VariantJointFieldJets
public import RieszChaos.Proofs.SchurOperator

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal NNReal RealInnerProductSpace

/-- Actual K_N linearized kernel Schur cap. The potential row is the
actual force row (already established for finite variant data), and the
same cap for columns follows from kernel oddness. -/
theorem w1_variant_generator_schur {α ρ t : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hρ : 0≤ρ)
    {Φ : ℝ→ℝ→Phase→Phase}
    [IsProbabilityMeasure (vlasovMeasure f 0)] [IsProbabilityMeasure (vlasovMeasure f t)]
    (hpush : MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hsm : Measurable (velocityScore f t)) (hEm : Measurable (variantRieszField α ρ χ f t))
    {B E C : ℝ} (hB : 0≤B) (hE : 0≤E) (hC : 0≤C)
    (hscore : ∀ z,‖velocityScore f t z‖≤B)
    (hfield : ∀ x,‖variantRieszField α ρ χ f t x‖≤E)
    (hpot : ∀ x,∫⁻ w : Phase,ENNReal.ofReal ‖variantKernel α ρ χ (x-w.1)‖
      ∂(vlasovMeasure f t)≤ENNReal.ofReal C) :
    IsSchurKernel (vlasovMeasure f 0) (w1VariantPulledKernel α ρ χ f Φ t) ∧
    (∀ z,∫⁻ w,‖w1VariantPulledKernel α ρ χ f Φ t z w‖ₑ ∂(vlasovMeasure f 0)≤ENNReal.ofReal (B*(C+E))) ∧
    ∀ z,∫⁻ w,‖w1VariantPulledKernel α ρ χ f Φ t w z‖ₑ ∂(vlasovMeasure f 0)≤ENNReal.ofReal (B*(C+E)) := by
  let μ := vlasovMeasure f t
  let K := variantKernel α ρ χ
  let G := variantRieszField α ρ χ f t
  have hKm : Measurable K := w1_variant_kernel_measurable α ρ χ hχ hα hρ
  have hLin : Measurable (Function.uncurry (w1VariantLinearisedKernel α ρ χ f t)) := by
    unfold Function.uncurry w1VariantLinearisedKernel position
    exact (hsm.comp measurable_fst).inner ((hKm.comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))).sub (hEm.comp (measurable_fst.comp measurable_fst)))
  have hK := pr_uncurry_comp_measurable (K:=w1VariantLinearisedKernel α ρ χ f t) hLin hpush.measurable
  have hCap (x : Pos) :
      (∫⁻ w : Phase,ENNReal.ofReal B*ENNReal.ofReal ‖K (x-w.1)‖+
        ENNReal.ofReal (B*E) ∂μ)≤ENNReal.ofReal (B*(C+E)) := by
    have hM : Measurable (fun w : Phase=>ENNReal.ofReal ‖K (x-w.1)‖) :=
      (hKm.comp (measurable_const.sub measurable_fst)).norm.ennreal_ofReal
    rw [lintegral_add_right _ measurable_const,lintegral_const_mul _ hM,lintegral_const,measure_univ,mul_one,
      mul_add,ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hB]
    rw [ENNReal.ofReal_mul hB]
    exact add_le_add (mul_le_mul' le_rfl (hpot x)) le_rfl
  have hb (z w : Phase) :
      ‖w1VariantLinearisedKernel α ρ χ f t z w‖ₑ ≤
        ENNReal.ofReal B*ENNReal.ofReal ‖K (z.1-w.1)‖+ENNReal.ofReal (B*E) := by
    rw [←ENNReal.ofReal_mul hB,←ENNReal.ofReal_add (by positivity) (by positivity),Real.eNorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    unfold w1VariantLinearisedKernel position
    have H := (abs_real_inner_le_norm (velocityScore f t z) (K (z.1-w.1)-G z.1)).trans
      (mul_le_mul (hscore z) ((norm_sub_le _ _).trans (add_le_add le_rfl (hfield z.1))) (norm_nonneg _) hB)
    exact H.trans_eq (by ring)
  have hrow (z : Phase) : (∫⁻ w,‖w1VariantPulledKernel α ρ χ f Φ t z w‖ₑ ∂(vlasovMeasure f 0))≤
      ENNReal.ofReal (B*(C+E)) := by
    let J (w : Phase) := ‖w1VariantLinearisedKernel α ρ χ f t (Φ t 0 z) w‖ₑ
    have hJ : Measurable J := (hLin.comp (measurable_const.prodMk measurable_id)).eNorm
    change (∫⁻ p,J (Φ t 0 p) ∂(vlasovMeasure f 0))≤_
    rw [hpush.lintegral_comp hJ]
    exact (lintegral_mono fun w=>hb (Φ t 0 z) w).trans (hCap (Φ t 0 z).1)
  have hcol (z : Phase) : (∫⁻ w,‖w1VariantPulledKernel α ρ χ f Φ t w z‖ₑ ∂(vlasovMeasure f 0))≤
      ENNReal.ofReal (B*(C+E)) := by
    let J (w : Phase) := ‖w1VariantLinearisedKernel α ρ χ f t w (Φ t 0 z)‖ₑ
    have hJ : Measurable J := (hLin.comp (measurable_id.prodMk measurable_const)).eNorm
    change (∫⁻ p,J (Φ t 0 p) ∂(vlasovMeasure f 0))≤_
    rw [hpush.lintegral_comp hJ]
    refine (lintegral_mono fun w=>?_).trans (hCap (Φ t 0 z).1)
    have H := hb w (Φ t 0 z)
    have he : K (w.1-(Φ t 0 z).1) = -K ((Φ t 0 z).1-w.1) := by
      unfold K; rw [←neg_sub,variantKernel_neg]
    rw [he,norm_neg] at H
    exact H
  let C' : NNReal := (B*(C+E)).toNNReal
  refine ⟨⟨hK,⟨C',ae_of_all _ fun z=>?_⟩,⟨C',ae_of_all _ fun z=>?_⟩⟩,hrow,hcol⟩
  · exact (hrow z).trans_eq (by rfl)
  · exact (hcol z).trans_eq (by rfl)

end RieszChaos.ProofsB
