module
public import RieszChaos.ProofsB.InfoData.VariantPhysicalComposition
public import RieszChaos.ProofsB.InfoGram.BoundedSpatialPotential

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

theorem w1_variant_s4_endpoint {α ρ T t : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hf : IsVariantClassicalVlasovOn α ρ χ T f) (ht : t∈fixedTimeInterval T)
    (hp : ∀ z,0<f t z) (hfm : Measurable (f t))
    [IsProbabilityMeasure (vlasovMeasure f t)]
    {F C : ℝ} (hF : 0≤F) (hC : 0≤C) (hcap : ∀ y,|spatialDensity f t y|≤F) :
    IsHilbertSchmidtKernel (vlasovMeasure f t) (schatten4PhysMajorant C) ∧
      kernelHSNorm (vlasovMeasure f t) (schatten4PhysMajorant C) ≤
        Real.sqrt (2*C^2*(F*(4*Real.pi)+2)) := by
  let μ := vlasovMeasure f t
  let ρ := spatialDensity f t
  let K := schatten4PhysMajorant C
  let D := 2*C^2*(F*(4*Real.pi)+2)
  have hμ : μ univ=1 := measure_univ
  have hρ₀ (y : Pos) : 0≤ρ y :=
    integral_nonneg fun v=>(hp (y,v)).le
  have hρI : Integrable ρ := (hf.integrable t ht).integral_prod_left
  have hρm : Measurable ρ := hfm.stronglyMeasurable.integral_prod_right' (ν:=volume) |>.measurable
  have hsp (G : Pos→ENNReal) (hG : Measurable G) :
      (∫⁻ z : Phase,G z.1 ∂μ)=∫⁻ x : Pos,G x*ENNReal.ofReal (ρ x) := by
    change (∫⁻ z : Phase,G (position z) ∂oneParticleMeasure (f t))=_
    rw [w1_lintegral_position_density hfm hG]
    apply lintegral_congr
    intro x
    rw [←ofReal_integral_eq_lintegral_ofReal (hf.spatialDensity_integrable t ht x)
      (ae_of_all _ fun v=>(hp (x,v)).le)]
    rfl
  have hρM : (∫ x,ρ x)=1 := by
    have H := hsp (fun _=>1) measurable_const
    change (∫⁻ _ : Phase, 1 ∂μ) = ∫⁻ x : Pos,(1:ℝ≥0∞)*ENNReal.ofReal (ρ x) at H
    rw [lintegral_const,hμ,mul_one] at H
    simp only [one_mul] at H
    rw [← ofReal_integral_eq_lintegral_ofReal hρI (Filter.Eventually.of_forall hρ₀)] at H
    exact ENNReal.ofReal_eq_one.mp H.symm
  have hKm : Measurable (Function.uncurry K) := by unfold K schatten4PhysMajorant position; fun_prop
  have hSlice (p : Phase) :
      (∫⁻ q : Phase,ENNReal.ofReal (K p q)^2 ∂μ)≤ENNReal.ofReal D := by
    let G (x : Pos) := ENNReal.ofReal ((C*(1+‖p.1-x‖^(-(1:ℝ))))^2)
    have hG : Measurable G := by unfold G; fun_prop
    have he (q : Phase) : ENNReal.ofReal (K p q)^2=G q.1 := by
      unfold G K schatten4PhysMajorant position
      rw [ENNReal.ofReal_pow (mul_nonneg hC (by positivity))]
    simp_rw [he]
    rw [hsp G hG]
    obtain ⟨hI,hB⟩ := infoGram_bounded_spatial_potential ρ hρm hρ₀ hρI hρM hF
      (fun y=>(le_abs_self _).trans (hcap y)) p.1
    let Q (x : Pos) := ‖p.1-x‖^(-(2:ℝ))
    have hQ₀ (x) : 0≤Q x := Real.rpow_nonneg (norm_nonneg _) _
    have hI' : Integrable (fun x=>2*C^2*(ρ x+ρ x*Q x)) := (hρI.add hI).const_mul _
    calc
      _ ≤ ∫⁻ x,ENNReal.ofReal (2*C^2*(ρ x+ρ x*Q x)) := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal ((C*(1+‖p.1-x‖^(-(1:ℝ))))^2)*ENNReal.ofReal (ρ x) ≤ _
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        let r := ‖p.1-x‖^(-(1:ℝ))
        have heq : r^2=Q x := by
          dsimp [r,Q]
          rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
          norm_num
        have hc : (C*(1+r))^2*ρ x ≤ 2*C^2*(ρ x+ρ x*r^2) := by
          have h := mul_nonneg (mul_nonneg (sq_nonneg C) (hρ₀ x)) (sq_nonneg (r-1))
          nlinarith only [h]
        simpa only [heq] using hc
      _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hI'
          (Filter.Eventually.of_forall fun x=>by positivity [hρ₀ x,hQ₀ x]),
          integral_const_mul,integral_add hρI hI,hρM]
        apply ENNReal.ofReal_le_ofReal
        have h₂ : 0≤2*C^2 := by positivity
        exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) hB) h₂).trans_eq
          (by dsimp [D]; ring)
  have hSq : (∫⁻ p : Phase×Phase,ENNReal.ofReal (K p.1 p.2)^2 ∂(μ.prod μ))≤ENNReal.ofReal D := by
    have hM : Measurable (fun p : Phase×Phase=>ENNReal.ofReal (K p.1 p.2)^2) :=
      (ENNReal.measurable_ofReal.comp hKm).pow_const 2
    rw [lintegral_prod _ hM.aemeasurable]
    refine (lintegral_mono hSlice).trans_eq ?_
    rw [lintegral_const,hμ,mul_one]
  have he (p : Phase×Phase) :
      ENNReal.ofReal ((K p.1 p.2)^2) = ENNReal.ofReal (K p.1 p.2)^2 :=
    ENNReal.ofReal_pow (schatten4PhysMajorant_nonneg hC p.1 p.2) 2
  have hI : Integrable (fun p : Phase×Phase=>(K p.1 p.2)^2) (μ.prod μ) := by
    refine ⟨(hKm.pow_const 2).aestronglyMeasurable,?_⟩
    change (∫⁻ p : Phase×Phase,‖(K p.1 p.2)^2‖ₑ ∂(μ.prod μ)) < ⊤
    have hEq (p : Phase×Phase) : ‖(K p.1 p.2)^2‖ₑ = ENNReal.ofReal (K p.1 p.2)^2 := by
      rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg _),he]
    simp only [hEq]
    exact hSq.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hKm.aestronglyMeasurable).mpr hI,?_⟩
  have hB : kernelHSNormSq μ K≤D := by
    dsimp only [kernelHSNormSq]
    have hSq' : (∫⁻ p : Phase×Phase,ENNReal.ofReal ((K p.1 p.2)^2) ∂(μ.prod μ)) ≤
        ENNReal.ofReal D := by simp only [he]; exact hSq
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _=>sq_nonneg _)] at hSq'
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [D]; positivity [Real.pi_pos])).mp hSq'
  exact Real.sqrt_le_sqrt hB


end RieszChaos.ProofsB
