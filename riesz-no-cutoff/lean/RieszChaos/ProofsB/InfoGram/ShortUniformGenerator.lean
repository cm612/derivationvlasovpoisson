module

public import RieszChaos.ProofsB.InfoGram.ShortSpatialMarginal
public import RieszChaos.ProofsB.InfoGram.BoundedSpatialPotential
public import RieszChaos.ProofsB.InfoGram.ShortPropagatorData
public import RieszChaos.Proofs.TbModel

/-! # A uniform actual generator norm on the short physical interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal NNReal

/-- The uniform soft-frame Schur bound costs only a bounded spatial
density, probability mass, velocity score and field. -/
theorem infoGram_short_uniform_generator_with_rows {T t : ℝ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    (hT : 0<T) (ht : t∈softTimeInterval T) {F B E : ℝ} (hF : 0≤F) (hB : 0≤B) (hE : 0≤E)
    (hρ : ∀ x,|spatialDensity f t x|≤F)
    (hψ : ∀ p,‖velocityScore f t p‖≤B) (hfield : ∀ x,‖rieszField 2 f t x‖≤E)
    (A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
    (hA : RepresentsIntegralOperator (pulledBackKernel 2 f Φ t) A) :
    ‖A‖ ≤ B*(F*(4*Real.pi)+1+E) ∧
      (∀ z, (∫⁻ p,‖pulledBackKernel 2 f Φ t z p‖ₑ ∂(vlasovMeasure f 0))≤
        ENNReal.ofReal (B*(F*(4*Real.pi)+1+E))) ∧
      (∀ z, (∫⁻ p,‖pulledBackKernel 2 f Φ t p z‖ₑ ∂(vlasovMeasure f 0))≤
        ENNReal.ofReal (B*(F*(4*Real.pi)+1+E))) := by
  let μ := vlasovMeasure f t
  let ρ := spatialDensity f t
  let C := F*(4*Real.pi)+1
  letI := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT
  letI : IsProbabilityMeasure μ := ecm1_isProbabilityMeasure_vlasovMeasure H
    (ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT) ht
  have hρ₀ (y : Pos) : 0≤ρ y :=
    integral_nonneg fun v=>(SoftProfileCoulomb.positive_at hf ht (y,v)).le
  have hI : Integrable ρ := soft_spatialDensity_integrable hf ht
  have hm : Measurable ρ := (soft_spatialDensity_continuous hf ht).measurable
  have hMass : (∫ y,ρ y)=1 := by
    have V := infoGram_short_spatial_lintegral hf ht (fun _=>1) measurable_const
    change (∫⁻ _ : Phase,1 ∂μ)=∫⁻ y : Pos,(1:ℝ≥0∞)*ENNReal.ofReal (ρ y) at V
    rw [lintegral_const,measure_univ,mul_one] at V
    simp only [one_mul] at V
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hρ₀)] at V
    exact ENNReal.ofReal_eq_one.mp V.symm
  have hPot (x : Pos) : (∫⁻ w : Phase,ENNReal.ofReal ‖rieszKernel 2 (x-w.1)‖ ∂μ)≤
      ENNReal.ofReal C := by
    let G (y : Pos) := ENNReal.ofReal (‖x-y‖^(-(2:ℝ)))
    have hG : Measurable G := by dsimp [G]; fun_prop
    have hEq (w : Phase) : ENNReal.ofReal ‖rieszKernel 2 (x-w.1)‖=G w.1 := by
      congr 1
      by_cases h : x-w.1=0
      · simp [h,G,rieszKernel_zero]
      · rw [tb_K_norm h]
        rw [Real.rpow_neg (norm_nonneg _),Real.rpow_two]
    simp_rw [hEq]
    rw [infoGram_short_spatial_lintegral hf ht G hG]
    obtain ⟨hi,hb⟩ := infoGram_bounded_spatial_potential ρ hm hρ₀ hI hMass hF
      (fun y=>(le_abs_self _).trans (hρ y)) x
    have he (y : Pos) : G y*ENNReal.ofReal (ρ y)=ENNReal.ofReal (ρ y*‖x-y‖^(-(2:ℝ))) := by
      dsimp [G]
      rw [mul_comm,ENNReal.ofReal_mul (hρ₀ y)]
    change (∫⁻ y : Pos,G y*ENNReal.ofReal (ρ y))≤ENNReal.ofReal C
    simp_rw [he]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun y=>mul_nonneg (hρ₀ y) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact ENNReal.ofReal_le_ofReal hb
  have hΦm := (H.pushes_measure t ht).measurable
  have hLin : Measurable (Function.uncurry (linearisedKernel 2 f t)) := ecm1_linK_measurable hf hT ht
  have hK := pr_uncurry_comp_measurable (K:=linearisedKernel 2 f t) hLin hΦm
  have hCap (x : Pos) :
      (∫⁻ w : Phase,ENNReal.ofReal B*ENNReal.ofReal ‖rieszKernel 2 (x-w.1)‖+
        ENNReal.ofReal (B*E) ∂μ)≤ENNReal.ofReal (B*(C+E)) := by
    have hM : Measurable (fun w : Phase=>ENNReal.ofReal ‖rieszKernel 2 (x-w.1)‖) :=
      ((measurable_rieszKernel 2).comp (measurable_const.sub measurable_fst)).norm.ennreal_ofReal
    rw [lintegral_add_right _ measurable_const,lintegral_const_mul _ hM,lintegral_const,measure_univ,mul_one,
      mul_add,ENNReal.ofReal_add (by positivity [Real.pi_pos]) (by positivity),ENNReal.ofReal_mul hB]
    rw [ENNReal.ofReal_mul hB]
    exact add_le_add (mul_le_mul' le_rfl (hPot x)) le_rfl
  have hrow (z : Phase) : (∫⁻ p,‖pulledBackKernel 2 f Φ t z p‖ₑ ∂(vlasovMeasure f 0))≤
      ENNReal.ofReal (B*(C+E)) := by
    let J (w : Phase) := ‖linearisedKernel 2 f t (Φ t 0 z) w‖ₑ
    have hJ : Measurable J := (hLin.comp (measurable_const.prodMk measurable_id)).eNorm
    change (∫⁻ p,J (Φ t 0 p) ∂(vlasovMeasure f 0))≤_
    rw [(H.pushes_measure t ht).lintegral_comp hJ]
    exact (lintegral_mono fun w=>pr_enorm_linK_le hψ hfield hB (Φ t 0 z) w).trans
      (hCap (Φ t 0 z).1)
  have hcol (z : Phase) : (∫⁻ p,‖pulledBackKernel 2 f Φ t p z‖ₑ ∂(vlasovMeasure f 0))≤
      ENNReal.ofReal (B*(C+E)) := by
    let J (w : Phase) := ‖linearisedKernel 2 f t w (Φ t 0 z)‖ₑ
    have hJ : Measurable J := (hLin.comp (measurable_id.prodMk measurable_const)).eNorm
    change (∫⁻ p,J (Φ t 0 p) ∂(vlasovMeasure f 0))≤_
    rw [(H.pushes_measure t ht).lintegral_comp hJ]
    refine (lintegral_mono fun w=>?_).trans (hCap (Φ t 0 z).1)
    have H' := pr_enorm_linK_le hψ hfield hB w (Φ t 0 z)
    rw [pr_norm_riesz_sub_comm] at H'
    exact H'
  have hC : 0≤B*(C+E) := by dsimp [C]; positivity [Real.pi_pos]
  have H' := pr_norm_of_rep hK hA hC hC (Filter.Eventually.of_forall hrow)
    (Filter.Eventually.of_forall hcol)
  rw [← pow_two,Real.sqrt_sq hC] at H'
  exact ⟨H',hrow,hcol⟩

theorem infoGram_short_uniform_generator {T t : ℝ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    (hT : 0<T) (ht : t∈softTimeInterval T) {F B E : ℝ} (hF : 0≤F) (hB : 0≤B) (hE : 0≤E)
    (hρ : ∀ x,|spatialDensity f t x|≤F)
    (hψ : ∀ p,‖velocityScore f t p‖≤B) (hfield : ∀ x,‖rieszField 2 f t x‖≤E)
    (A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
    (hA : RepresentsIntegralOperator (pulledBackKernel 2 f Φ t) A) :
    ‖A‖ ≤ B*(F*(4*Real.pi)+1+E) :=
  (infoGram_short_uniform_generator_with_rows hf H hT ht hF hB hE hρ hψ hfield A hA).1

end RieszChaos.ProofsB
