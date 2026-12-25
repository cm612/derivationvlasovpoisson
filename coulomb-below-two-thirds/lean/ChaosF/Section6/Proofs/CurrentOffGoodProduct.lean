module
public import ChaosF.Section6.Proofs.CurrentOffsetJoint
public import ChaosF.Section6.Proofs.OffsetsToProduct

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical ChaosF.S6
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- The two-level good event yields a genuinely measurable product-law
event together with a deterministic choice of supported offsets. The
constant 4 instead of 2 is harmless when allocating confidence.
Unlike offsets_to_product, no measurability of the target/existential
list property is needed. -/
theorem current_offgood_product (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (s : ℝ),N₀≤N→F.Setup s P Bs T pad Cf cf N→
      ∀ (a : ℝ) (Q : Config N→(Fin N→Pos)→Prop),F.OffGood N s a Q→
      ∃ ξ : Fin N→Pos,(∀ i,‖ξ i‖≤1) ∧ ∃ H : Set (Config N),
        SampleGood a 4 (productLaw F.E.f s N) H ∧
        ∀ Z∈H,Q (currentOffsetUp (scRf N) Z ξ) ξ := by
  obtain ⟨C,_,N₀,hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  refine ⟨N₀,?_⟩
  intro F N s hN hS a Q hQ
  obtain ⟨hHprob,hOprob,hOunit,hpos⟩ := hdens F N s hN hS
  have hD : ∀ z,0<F.hatDens N s z := fun z=>(hpos z).1
  obtain ⟨G,hGm,hGQ,Gh,hGh,hGhb,hGin⟩ := hQ
  have hd : ChaosData T pad Cf cf F.E.f := by rw [←hS.time]; exact hS.env.data
  have hθT : F.θ≤T := by have h:=hS.ok.stop; rwa [hS.time] at h
  have hsI : s∈Icc (0:ℝ) T := ⟨hS.ok.start.trans hS.mem.1,hS.mem.2.trans hθT⟩
  have hpad := hd.pad_pos
  have hsW : s∈paddedWindow T pad := by
    simp only [paddedWindow,Set.mem_Ioo]
    constructor <;> linarith [hsI.1,hsI.2]
  have hfc : Continuous (F.E.f s) := od_slice_cont hd hsW
  have hfm : Measurable (F.E.f s) := hfc.measurable
  have hfpos : ∀ z,0<F.E.f s z := fun z=>hd.positive s hsW z
  have hfint : Integrable (F.E.f s) := (hd.probability s hsW).1
  have hfone : ∫ z,F.E.f s z=1 := (hd.probability s hsW).2
  have hψB : IsBump 1 F.P.ψ := by rw [hS.prof]; exact hP.ψ
  have hψc := hψB.smooth.continuous
  have hψm := hψc.measurable
  have hψnn := hψB.nonneg
  have hψcs : HasCompactSupport F.P.ψ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Pos) 1)
    intro x hx
    apply hψB.support x
    simp only [Metric.mem_closedBall,dist_zero_right,not_le] at hx
    exact hx
  have hψi : Integrable F.P.ψ := od_weight_int hψc hψcs
  have hψ1 : ∫⁻ x,ENNReal.ofReal (F.P.ψ x)=1 := by
    rw [←ofReal_integral_eq_lintegral_ofReal hψi (ae_of_all _ hψnn),hψB.one,ENNReal.ofReal_one]
  have hf1 : ∫⁻ z,ENNReal.ofReal (F.E.f s z)=1 := by
    rw [←ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ (fun z=>(hfpos z).le)),hfone,ENNReal.ofReal_one]
  let ν₀ : Measure Pos := volume.withDensity fun ξ=>ENNReal.ofReal (F.P.ψ ξ)
  have hν₀ : ν₀ univ=1 := by
    rw [show ν₀=volume.withDensity (fun ξ=>ENNReal.ofReal (F.P.ψ ξ)) from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hψ1]
  letI : IsProbabilityMeasure ν₀ := ⟨hν₀⟩
  let ν := Measure.pi (fun _ : Fin N=>ν₀)
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hνunit : ν₀ {x | 1<‖x‖}=0 := by
    have hset : MeasurableSet {x : Pos | 1<‖x‖} := measurableSet_lt measurable_const (continuous_norm.measurable)
    rw [show ν₀=volume.withDensity (fun ξ=>ENNReal.ofReal (F.P.ψ ξ)) from rfl,withDensity_apply _ hset]
    calc
      _ = ∫⁻ x in {x : Pos | 1<‖x‖},(0:ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hset] with x hx
        rw [hψB.support x hx,ENNReal.ofReal_zero]
      _ = 0 := by simp
  have hunit : ∀ᵐ ξ∂ν,∀ i,‖ξ i‖≤1 :=
    op_unit_ae (ν:=fun _ : Fin N=>ν₀) (fun _=>hνunit)
  let μ := productLaw F.E.f s N
  have hσ : SigmaFinite (volume : Measure Phase) := by rw [Measure.volume_eq_prod]; infer_instance
  haveI : IsProbabilityMeasure μ := by
    have hone : (volume.withDensity fun z=>ENNReal.ofReal (F.E.f s z)) univ=1 := by
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hf1]
    haveI : IsProbabilityMeasure (volume.withDensity fun z=>ENNReal.ofReal (F.E.f s z)) := ⟨hone⟩
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N=>volume.withDensity fun z=>ENNReal.ofReal (F.E.f s z))
    infer_instance
  let ψ := fun ξ : Fin N→Pos=>∏ i,ENNReal.ofReal (F.P.ψ (ξ i))
  let f := fun Z : Config N=>∏ i,ENNReal.ofReal (F.E.f s (Z i))
  let p := fun Zh : Config N=>∏ i,ENNReal.ofReal (F.hatDens N s (Zh i))
  let g := fun (Zh : Config N) (ξ : Fin N→Pos)=>∏ i,ENNReal.ofReal (F.offDens N s (Zh i) (ξ i))
  have hψ : Measurable ψ := Finset.measurable_prod _ fun i _=>(ENNReal.measurable_ofReal.comp hψm).comp (measurable_pi_apply i)
  have hf : Measurable f := Finset.measurable_prod _ fun i _=>(ENNReal.measurable_ofReal.comp hfm).comp (measurable_pi_apply i)
  have hν : ν=volume.withDensity ψ := by
    rw [volume_pi]
    exact op_pi_withDensity (N:=N) (volume : Measure Pos) (fun _ z=>ENNReal.ofReal (F.P.ψ z))
      (fun _=>ENNReal.measurable_ofReal.comp hψm) (fun _=>by rw [hψ1]; exact ENNReal.one_ne_top)
  have hμ : μ=volume.withDensity f := by
    rw [volume_pi]
    exact op_pi_withDensity (N:=N) (volume : Measure Phase) (fun _ z=>ENNReal.ofReal (F.E.f s z))
      (fun _=>ENNReal.measurable_ofReal.comp hfm) (fun _=>by rw [hf1]; exact ENNReal.one_ne_top)
  have hoffm (z : Phase) : Measurable (fun ξ : Pos=>ENNReal.ofReal (F.offDens N s z ξ)) := by
    have hc : Continuous (fun ξ : Pos=>F.P.ψ ξ*F.E.f s (z.1-scRf N • ξ,z.2)/F.hatDens N s z) :=
      (hψc.mul (od_shift_cont hfc (scRf N) z)).div_const _
    exact ENNReal.measurable_ofReal.comp hc.measurable
  have hg (Zh : Config N) : Measurable (g Zh) :=
    Finset.measurable_prod _ fun i _=>(hoffm (Zh i)).comp (measurable_pi_apply i)
  have hνh (Zh : Config N) : (Measure.pi fun i=>F.offLaw N s (Zh i))=volume.withDensity (g Zh) := by
    rw [volume_pi]
    exact op_pi_withDensity (N:=N) (volume : Measure Pos) (fun i ξ=>ENNReal.ofReal (F.offDens N s (Zh i) ξ))
      (fun i=>hoffm (Zh i)) (fun i=>op_lint_ne_top (show F.offLaw N s (Zh i) univ=1 from by
        haveI := hOprob (Zh i)
        exact measure_univ))
  have hfactor (Zh : Config N) (ξ : Fin N→Pos) : ψ ξ*f (currentOffsetDown (scRf N) Zh ξ)=p Zh*g Zh ξ := by
    unfold ψ f p g
    rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _=>op_ofReal_factor (hψnn _) (hD _)
  let H : Set ((Fin N→Pos)×Config N) := {x | (currentOffsetUp (scRf N) x.2 x.1,x.1)∈G}
  have hHm : MeasurableSet H := by
    apply hGm.preimage
    unfold currentOffsetUp
    fun_prop
  have hmass : (ν.prod μ) Hᶜ=
      ∫⁻ Zh,p Zh*(Measure.pi fun i=>F.offLaw N s (Zh i)) {ξ | (Zh,ξ)∉G} :=
    current_offset_joint_mass (scRf N) μ ν (fun Zh=>Measure.pi fun i=>F.offLaw N s (Zh i))
      f ψ p g hf hψ hg hμ hν hνh hfactor G hGm
  have hjoint : Continuous (fun x : Phase×Pos=>F.P.ψ x.2*F.E.f s (x.1.1-scRf N • x.2,x.1.2)) := by
    exact (hψc.comp continuous_snd).mul (hfc.comp (by fun_prop))
  have hhatm : Measurable (F.hatDens N s) := (hjoint.stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure Pos))).measurable
  have hpM : Measurable p := Finset.measurable_prod _ fun i _=>(ENNReal.measurable_ofReal.comp hhatm).comp (measurable_pi_apply i)
  have hHat : (Measure.pi fun _ : Fin N=>F.hatLaw N s)=volume.withDensity p := by
    rw [volume_pi]
    haveI := hHprob
    exact op_pi_withDensity (N:=N) (volume : Measure Phase) (fun _ z=>ENNReal.ofReal (F.hatDens N s z))
      (fun _=>ENNReal.measurable_ofReal.comp hhatm) (fun _=>op_lint_ne_top (show F.hatLaw N s univ=1 from measure_univ))
  have hpint : ∫⁻ Zh,p Zh=1 := by
    haveI := hHprob
    have h : (Measure.pi fun _ : Fin N=>F.hatLaw N s) univ=1 := measure_univ
    rwa [hHat,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-a*likelihoodScale N))
  have hbound (Zh : Config N) : p Zh*(Measure.pi fun i=>F.offLaw N s (Zh i)) {ξ | (Zh,ξ)∉G}≤
      d*p Zh+Ghᶜ.indicator p Zh := by
    haveI : ∀ i,IsProbabilityMeasure (F.offLaw N s (Zh i)) := fun i=>hOprob (Zh i)
    by_cases hz : Zh∈Gh
    · rw [Set.indicator_of_notMem (show Zh∉Ghᶜ from fun h=>h hz),add_zero,mul_comm d]
      exact mul_le_mul_left' (hGin Zh hz) _
    · rw [Set.indicator_of_mem (show Zh∈Ghᶜ from hz)]
      exact (mul_le_mul_left' prob_le_one _).trans (by rw [mul_one]; exact le_add_self)
  have hmass' : (ν.prod μ) Hᶜ≤ENNReal.ofReal (2*Real.exp (-a*likelihoodScale N)) := by
    rw [hmass]
    refine (lintegral_mono hbound).trans ?_
    rw [lintegral_add_left (measurable_const.mul hpM),lintegral_const_mul _ hpM,hpint,mul_one,
      lintegral_indicator hGh.compl,←withDensity_apply _ hGh.compl,←hHat]
    -- use the coarse exceptional probability
    exact (show d+(Measure.pi fun _ : Fin N=>F.hatLaw N s) Ghᶜ≤
      ENNReal.ofReal (2*Real.exp (-a*likelihoodScale N)) from by
      calc
        _ ≤ d+d := add_le_add le_rfl hGhb
        _ = _ := by unfold d; rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring)
  have hstrict : ENNReal.ofReal (2*Real.exp (-a*likelihoodScale N))<
      ENNReal.ofReal (4*Real.exp (-a*likelihoodScale N)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0<4*Real.exp (-a*likelihoodScale N))).2 (by linarith [Real.exp_pos (-a*likelihoodScale N)])
  obtain ⟨ξ,hξ,J,hJ,hJb,hgood⟩ := current_section_choice μ ν H hHm
    {ξ | ∀ i,‖ξ i‖≤1} hunit _ _ hstrict hmass'
  exact ⟨ξ,hξ,J,⟨hJ,hJb⟩,fun Z hZ=>hGQ _ (hgood Z hZ)⟩

end ChaosF.Proofs
