module
public import RieszChaos.ProofsB.InfoData.VariantOperatorCoreRow
public import RieszChaos.ProofsB.InfoData.VariantOperatorContinuity

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- Actual generator with the auxiliary near-origin cutoff, retaining
the true centering field of the physical variant. -/
noncomputable def w1VariantAuxPulledKernel (α ρ d : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z w : Phase) : ℝ :=
  inner ℝ (velocityScore f t (Φ t 0 z))
    (w1VariantAuxKernel α ρ d χ ((Φ t 0 z).1-(Φ t 0 w).1)-variantRieszField α ρ χ f t (Φ t 0 z).1)

/-- The actual variant generator is norm-continuous, uniformly using
the Coulomb omitted-core row. The original cutoff and exponent are
not modified in the conclusion. -/
theorem w1_variant_actual_operator_continuity {α ρ T : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    {Φ : ℝ → ℝ → Phase → Phase} [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hpush : ∀ t∈fixedTimeInterval T,MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hΦc : Continuous (fun p : ℝ×Phase=>Φ p.1 0 p.2))
    (hsc : Continuous (fun p : ℝ×Phase=>velocityScore f p.1 p.2))
    (hEc : Continuous (fun p : ℝ×Pos=>variantRieszField α ρ χ f p.1 p.2))
    (hfm : ∀ t∈fixedTimeInterval T,Measurable (f t))
    (hfp : ∀ t∈fixedTimeInterval T,∀ z,0≤f t z)
    (hfI : ∀ t∈fixedTimeInterval T,∀ x : Pos,Integrable (fun v : Pos=>f t (x,v)))
    {B E F : ℝ} (hB : 0≤B) (hE : 0≤E) (hF : 0≤F)
    (hscore : ∀ t∈fixedTimeInterval T,∀ z,‖velocityScore f t z‖≤B)
    (hfield : ∀ t∈fixedTimeInterval T,∀ x,‖variantRieszField α ρ χ f t x‖≤E)
    (hcap : ∀ t∈fixedTimeInterval T,∀ x,spatialDensity f t x≤F)
    (A : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hA : ∀ t∈fixedTimeInterval T,RepresentsIntegralOperator (w1VariantPulledKernel α ρ χ f Φ t) (A t))
    (hK : ∀ t∈fixedTimeInterval T,IsSchurKernel (vlasovMeasure f 0) (w1VariantPulledKernel α ρ χ f Φ t)) :
    ContinuousOn A (fixedTimeInterval T) := by
  apply w1_variant_operator_continuity_of_cutoffs (fixedTimeInterval T) _ A hA hK
  intro ε hε
  let C := 8*Real.pi*B*F
  have hC : 0≤C := by unfold C; positivity
  let d := min (1/2) (ε/(C+1))
  have hd : 0<d := lt_min (by norm_num) (div_pos hε (by positivity))
  have hd' : 2*d≤1 := by have H : d≤1/2 := min_le_left _ _; linarith
  have hsmall : C*d≤ε := by
    have H : d≤ε/(C+1) := min_le_right _ _
    have H' := (le_div_iff₀ (by positivity : 0<C+1)).mp H
    nlinarith
  let J := w1VariantAuxPulledKernel α ρ d χ f Φ
  let M := B*(d^(-α)+E)
  have hM : 0≤M := by unfold M; positivity
  have hAuc := w1_variant_aux_kernel_continuous (α:=α) hχ hρ hd
  refine ⟨J,M,hM,?_,?_,?_,?_,?_⟩
  · intro t ht
    have hφt : Continuous (Φ t 0) := hΦc.comp (continuous_const.prodMk continuous_id)
    have hst : Continuous (velocityScore f t) := hsc.comp (continuous_const.prodMk continuous_id)
    have hEt : Continuous (variantRieszField α ρ χ f t) := hEc.comp (continuous_const.prodMk continuous_id)
    unfold J w1VariantAuxPulledKernel Function.uncurry
    exact ((hst.comp hφt).comp continuous_fst).inner
      ((hAuc.comp (((hφt.fst).comp continuous_fst).sub ((hφt.fst).comp continuous_snd))).sub
        ((hEt.comp hφt.fst).comp continuous_fst)) |>.measurable
  · intro t ht z w
    unfold J w1VariantAuxPulledKernel M
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hscore t ht _)
      ((norm_sub_le _ _).trans (add_le_add (w1_variant_aux_kernel_bound hχ hα hρ hd _) (hfield t ht _))) (norm_nonneg _) hB)
  · intro z w
    have hz : Continuous (fun t=>Φ t 0 z) := hΦc.comp (continuous_id.prodMk continuous_const)
    have hw : Continuous (fun t=>Φ t 0 w) := hΦc.comp (continuous_id.prodMk continuous_const)
    unfold J w1VariantAuxPulledKernel
    exact ((hsc.comp (continuous_id.prodMk hz)).inner
      ((hAuc.comp (hz.fst.sub hw.fst)).sub (hEc.comp (continuous_id.prodMk hz.fst)))).continuousOn
  · intro t ht
    apply ae_of_all
    intro z
    let q := Φ t 0 z
    let H (w : Phase) := ENNReal.ofReal ‖variantKernel α ρ χ (q.1-w.1)-w1VariantAuxKernel α ρ d χ (q.1-w.1)‖
    have hHm : Measurable H :=
      (((w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ).sub hAuc.measurable).comp
        (measurable_const.sub measurable_fst)).norm.ennreal_ofReal
    have hHr := w1_variant_aux_force_row hχ hα hρ hd hd' t F hF (hfm t ht) (hfp t ht) (hfI t ht) (hcap t ht) q.1
    have hdom (w : Phase) : ‖w1VariantPulledKernel α ρ χ f Φ t z w-J t z w‖ₑ≤
        ENNReal.ofReal B*H (Φ t 0 w) := by
      unfold w1VariantPulledKernel w1VariantLinearisedKernel J w1VariantAuxPulledKernel H position q
      rw [←inner_sub_right,sub_sub_sub_cancel_right,Real.eNorm_eq_ofReal_abs,←ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hscore t ht _) (norm_nonneg _)))
    calc
      _≤∫⁻ w,ENNReal.ofReal B*H (Φ t 0 w) ∂vlasovMeasure f 0 := lintegral_mono hdom
      _=ENNReal.ofReal B*(∫⁻ w,H w ∂vlasovMeasure f t) := by
        change (∫⁻ w,ENNReal.ofReal B*(H ∘ Φ t 0) w ∂vlasovMeasure f 0)=_
        rw [lintegral_const_mul _ (hHm.comp (hpush t ht).measurable)]
        congr 1
        exact (hpush t ht).lintegral_comp hHm
      _≤ENNReal.ofReal ε := by
        calc
          _≤ENNReal.ofReal B*ENNReal.ofReal (8*Real.pi*F*d) := mul_le_mul' le_rfl hHr
          _=ENNReal.ofReal (C*d) := by rw [←ENNReal.ofReal_mul hB]; congr 1; unfold C; ring
          _≤_ := ENNReal.ofReal_le_ofReal hsmall
  · intro t ht
    apply ae_of_all
    intro z
    let q := Φ t 0 z
    let H (w : Phase) := ENNReal.ofReal ‖variantKernel α ρ χ (q.1-w.1)-w1VariantAuxKernel α ρ d χ (q.1-w.1)‖
    have hHm : Measurable H :=
      (((w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ).sub hAuc.measurable).comp
        (measurable_const.sub measurable_fst)).norm.ennreal_ofReal
    have hHr := w1_variant_aux_force_row hχ hα hρ hd hd' t F hF (hfm t ht) (hfp t ht) (hfI t ht) (hcap t ht) q.1
    have hdom (w : Phase) : ‖w1VariantPulledKernel α ρ χ f Φ t w z-J t w z‖ₑ≤
        ENNReal.ofReal B*H (Φ t 0 w) := by
      unfold w1VariantPulledKernel w1VariantLinearisedKernel J w1VariantAuxPulledKernel H position q
      rw [←inner_sub_right,sub_sub_sub_cancel_right,Real.eNorm_eq_ofReal_abs,←ENNReal.ofReal_mul hB]
      apply ENNReal.ofReal_le_ofReal
      have he : (Φ t 0 w).1-(Φ t 0 z).1 = -((Φ t 0 z).1-(Φ t 0 w).1) := by abel
      have haux (v : Pos) : w1VariantAuxKernel α ρ d χ (-v) = -w1VariantAuxKernel α ρ d χ v := by
        unfold w1VariantAuxKernel
        rw [norm_neg,variantKernel_neg,smul_neg]
      rw [he,variantKernel_neg,haux,neg_sub_neg]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        (hscore t ht _) (norm_nonneg _)).trans_eq (by rw [norm_sub_rev]))
    calc
      _≤∫⁻ w,ENNReal.ofReal B*H (Φ t 0 w) ∂vlasovMeasure f 0 := lintegral_mono hdom
      _=ENNReal.ofReal B*(∫⁻ w,H w ∂vlasovMeasure f t) := by
        change (∫⁻ w,ENNReal.ofReal B*(H ∘ Φ t 0) w ∂vlasovMeasure f 0)=_
        rw [lintegral_const_mul _ (hHm.comp (hpush t ht).measurable)]
        congr 1
        exact (hpush t ht).lintegral_comp hHm
      _≤ENNReal.ofReal ε := by
        calc
          _≤ENNReal.ofReal B*ENNReal.ofReal (8*Real.pi*F*d) := mul_le_mul' le_rfl hHr
          _=ENNReal.ofReal (C*d) := by rw [←ENNReal.ofReal_mul hB]; congr 1; unfold C; ring
          _≤_ := ENNReal.ofReal_le_ofReal hsmall

end RieszChaos.ProofsB
