module

public import RieszChaos.ProofsB.InfoGram.BoundedSpatialPair
public import RieszChaos.ProofsB.InfoData.VariantLinearisedKernel
public import RieszChaos.ProofsB.Schatten4Majorant

/-! # Physical composition majorant on the actual short variant strip -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace ENNReal

/-- The two appearances of the actual variant physical kernel have the
inverse-distance composition bound needed for Schatten class four.
The constant is controlled solely by uniform density, field and score
caps on the observed short time strip. -/
theorem w1_variant_physical_comp {α ρ T : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hf : IsVariantClassicalVlasovOn α ρ χ T f) {s : ℝ} (hs : s∈fixedTimeInterval T)
    (hp : ∀ z,0<f s z) (hfm : Measurable (f s))
    [IsProbabilityMeasure (vlasovMeasure f s)]
    {F CE B : ℝ} (hF : 0≤F) (hCE : 0≤CE) (hB : 0≤B)
    (hcap : ∀ x, |spatialDensity f s x|≤F)
    (hE : ∀ x, ‖variantRieszField α ρ χ f s x‖≤CE)
    (hψ : ∀ p, ‖velocityScore f s p‖≤B) :
    let C := (B*(1+CE))^2*(F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1)
    ∀ᵐ p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)),
      (∫⁻ w,‖w1VariantLinearisedKernel α ρ χ f s w p.1 * w1VariantLinearisedKernel α ρ χ f s w p.2‖ₑ
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (schatten4PhysMajorant C p.1 p.2) := by
  intro C
  let μ := vlasovMeasure f s
  let dens := spatialDensity f s
  let K := B*(1+CE)
  let L := F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1
  have hK : 0≤K := by dsimp [K]; positivity
  have hρ₀ (x : Pos) : 0≤dens x :=
    integral_nonneg fun v=>(hp (x,v)).le
  have hρi : Integrable dens := (hf.integrable s hs).integral_prod_left
  have hρm : Measurable dens :=
    hfm.stronglyMeasurable.integral_prod_right' (ν:=volume) |>.measurable
  have hsp (G : Pos→ℝ≥0∞) (hG : Measurable G) :
      (∫⁻ z : Phase,G z.1 ∂μ)=∫⁻ x : Pos,G x*ENNReal.ofReal (dens x) := by
    change (∫⁻ z : Phase,G (position z) ∂oneParticleMeasure (f s))=_
    rw [w1_lintegral_position_density hfm hG]
    apply lintegral_congr
    intro x
    rw [←ofReal_integral_eq_lintegral_ofReal (hf.spatialDensity_integrable s hs x)
      (ae_of_all _ fun v=>(hp (x,v)).le)]
    rfl
  have hρMass : (∫ x,dens x)=1 := by
    have h := hsp (fun _=>1) measurable_const
    change (∫⁻ _ : Phase, 1 ∂μ) = ∫⁻ x : Pos,(1:ℝ≥0∞)*ENNReal.ofReal (dens x) at h
    rw [lintegral_const,measure_univ,mul_one] at h
    simp only [one_mul] at h
    rw [← ofReal_integral_eq_lintegral_ofReal hρi (Filter.Eventually.of_forall hρ₀)] at h
    exact ENNReal.ofReal_eq_one.mp h.symm
  have habs (w p : Phase) :
      |w1VariantLinearisedKernel α ρ χ f s w p| ≤ K*(‖w.1-p.1‖^(-(2:ℝ))+1) :=
    w1_variant_linearised_dom hχ hα hρ f s B CE hB hCE hψ hE w p
  have hdiag : ∀ᵐ p ∂(μ.prod μ), p.1.1≠p.2.1 := by
    have hM : MeasurableSet {p : Phase×Phase | p.1.1≠p.2.1} :=
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd)).compl
    rw [Measure.ae_prod_iff_ae_ae hM]
    filter_upwards with p
    have hzero : μ ({p.1} ×ˢ (univ:Set Pos))=0 := by
      have hv : (volume : Measure Phase) ({p.1} ×ˢ (univ:Set Pos))=0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod,measure_singleton,zero_mul]
      unfold μ vlasovMeasure
      rw [withDensity_apply _ ((measurableSet_singleton _).prod MeasurableSet.univ),
        Measure.restrict_eq_zero.mpr hv]
      simp
    rw [ae_iff]
    apply measure_mono_null _ hzero
    intro w hw
    exact ⟨by simpa only [mem_setOf_eq,ne_eq,not_not,mem_singleton_iff,eq_comm] using hw,trivial⟩
  filter_upwards [hdiag] with p hp
  let G (z : Pos) : ℝ := (‖z-p.1.1‖^(-(2:ℝ))+1)*(‖z-p.2.1‖^(-(2:ℝ))+1)
  have hGm : Measurable G := by unfold G; fun_prop
  have hG₀ (z) : 0≤G z := by unfold G; positivity
  obtain ⟨hInt,hBound⟩ := infoGram_bounded_spatial_pair dens hρm hρ₀ hρi hρMass hF
    (fun z=>(le_abs_self _).trans (hcap z)) p.1.1 p.2.1 hp
  have hConv : (∫⁻ w : Phase, ENNReal.ofReal (G w.1) ∂μ) ≤
      ENNReal.ofReal (L*(1+‖p.1.1-p.2.1‖⁻¹)) := by
    have hGm' : Measurable (fun z : Pos=>ENNReal.ofReal (G z)) := ENNReal.measurable_ofReal.comp hGm
    rw [hsp _ hGm']
    simp_rw [← ENNReal.ofReal_mul (hG₀ _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall
      fun z=>mul_nonneg (hG₀ z) (hρ₀ z))]
    exact ENNReal.ofReal_le_ofReal hBound
  calc
    _ ≤ ∫⁻ w : Phase, ENNReal.ofReal (K^2)*ENNReal.ofReal (G w.1) ∂μ := by
      apply lintegral_mono
      intro w
      change ‖w1VariantLinearisedKernel α ρ χ f s w p.1 * w1VariantLinearisedKernel α ρ χ f s w p.2‖ₑ ≤ ENNReal.ofReal (K^2)*ENNReal.ofReal (G w.1)
      rw [Real.eNorm_eq_ofReal_abs,abs_mul,← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul (habs w p.1) (habs w p.2) (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp [G]; ring)
    _ ≤ _ := by
      have hGm' : Measurable (fun w : Phase=>ENNReal.ofReal (G w.1)) :=
        ENNReal.measurable_ofReal.comp (hGm.comp measurable_fst)
      rw [lintegral_const_mul _ hGm']
      refine (mul_le_mul' le_rfl hConv).trans_eq ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      unfold schatten4PhysMajorant position C K L
      rw [Real.rpow_neg_one]
      ring

end RieszChaos.ProofsB
