module
public import ThermalChaos.Paths.Transfer.Assembly

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem absolute_time_integral_le (f : ℝ→ℝ) (hf : Measurable f) (T m b : ℝ)
    (hT : 0<T) (hb : 0≤b) (h : (∫⁻ t in Icc 0 T,ENNReal.ofReal |f t-m|)≤ENNReal.ofReal b) :
    |(∫ t in Icc 0 T,f t)-T*m|≤b := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  have hfin : HasFiniteIntegral (fun t=>f t-m) μ := by
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hI : Integrable (fun t=>f t-m) μ := ⟨(hf.sub_const _).aestronglyMeasurable,hfin⟩
  have hi : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc];exact ENNReal.ofReal_lt_top⟩
  have hF : Integrable f μ := by
    have he : (fun t=>f t-m+m)=f := by funext t;ring
    rw [←he]
    exact hI.add (integrable_const _)
  have hreal : (∫ t,|f t-m| ∂μ)≤b := by
    have habs : Integrable (fun t=>|f t-m|) μ := by simpa only [Real.norm_eq_abs] using hI.norm
    rw [←ofReal_integral_eq_lintegral_ofReal habs (ae_of_all _ fun _=>abs_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp h
  have hconst : (∫ _t : ℝ in Icc 0 T,m)=T*m := by
    rw [setIntegral_const,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT.le,smul_eq_mul]
  rw [←hconst,←integral_sub hF (integrable_const _)]
  have hle : |∫ t,f t-m ∂μ|≤∫ t,|f t-m| ∂μ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=μ) (fun t=>f t-m))
  exact hle.trans hreal

theorem time_markov_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (G : Set α) (hG : MeasurableSet G) (T m b C : ℝ) (hT : 0<T) (hb : 0<b) (hC : 0≤C)
    (f : ℝ→α→ℝ) (hf : Measurable (Function.uncurry f))
    (hmean : ∀ t∈Icc 0 T,(∫⁻ x in G,ENNReal.ofReal |f t x-m| ∂μ)≤ENNReal.ofReal C) :
    μ {x | ¬ (x∈G → |(∫ t in Icc 0 T,f t x)-T*m|≤b)} ≤ ENNReal.ofReal (T*C/b) := by
  let ν := μ.restrict G
  let dt := (volume : Measure ℝ).restrict (Icc 0 T)
  let H := fun x=>∫⁻ t in Icc 0 T,ENNReal.ofReal |f t x-m|
  have hfm : Measurable (fun z : ℝ×α=>ENNReal.ofReal |f z.1 z.2-m|) :=
    (continuous_abs.measurable.comp (hf.sub_const _)).ennreal_ofReal
  have hHm : Measurable H := hfm.lintegral_prod_left
  have hI : (∫⁻ x,H x ∂ν)≤ENNReal.ofReal (T*C) := by
    change (∫⁻ x,∫⁻ t,ENNReal.ofReal |f t x-m| ∂dt ∂ν)≤_
    rw [←lintegral_lintegral_swap (μ:=dt) (ν:=ν) (f:=fun t x=>ENNReal.ofReal |f t x-m|) hfm.aemeasurable]
    calc
      _≤∫⁻ _t : ℝ,ENNReal.ofReal C ∂dt := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hmean t ht
      _=_ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,←ENNReal.ofReal_mul hC,mul_comm]
  let E := {x | ENNReal.ofReal b≤H x}
  have hEm : MeasurableSet E := measurableSet_le measurable_const hHm
  have hsub : {x | ¬ (x∈G → |(∫ t in Icc 0 T,f t x)-T*m|≤b)}⊆E∩G := by
    intro x hx
    have hxG : x∈G := by
      by_contra h;exact hx (fun hg=>False.elim (h hg))
    refine ⟨?_,hxG⟩
    by_contra hn
    have hh : H x≤ENNReal.ofReal b := le_of_lt (lt_of_not_ge hn)
    have hfx : Measurable (fun t=>f t x) := hf.comp (measurable_id.prodMk measurable_const)
    exact hx (fun _=>absolute_time_integral_le (fun t=>f t x) hfx T m b hT hb.le hh)
  have hMark := mul_meas_ge_le_lintegral₀ (μ:=ν) hHm.aemeasurable (ENNReal.ofReal b)
  have hInv : ENNReal.ofReal (1/b)*ENNReal.ofReal b=1 := by
    rw [←ENNReal.ofReal_mul (by positivity)];field_simp; simp
  calc
    _≤μ (E∩G) := measure_mono hsub
    _=ν E := (Measure.restrict_apply hEm).symm
    _=ENNReal.ofReal (1/b)*(ENNReal.ofReal b*ν E) := by rw [←mul_assoc,hInv,one_mul]
    _≤ENNReal.ofReal (1/b)*ENNReal.ofReal (T*C) := by gcongr;exact hMark.trans hI
    _=_ := by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;ring

theorem force_integral_close_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (T : ℝ) (hT : 0 < T) (θ : ℝ) (hθ : 0 < θ)
    (hvel : PositionTransfer g s β Cρ a) (hL2 : ForceTransferL2 g s β Cρ a) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ,
      ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        initialLaw g β ρ N
          {Z | ¬ (Z ∈ commonLevel g s a ρ A T N (Mstar κ N) →
            |(∫ t in Icc 0 T, Yforce g ρ 0 (configPos (liveFlow g s t Z))) -
              T * ∫ X, Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N => mu g ρ)| ≤
                θ * T * (N:ℝ)^(-(1/3 : ℝ)))} ≤ ENNReal.ofReal (C * (N:ℝ)^(-α)) := by
  obtain ⟨κ₀,hκ₀,htr⟩ := force_error_transfer_of g hg s β Cρ a hβ hCρ hrow A hA T hT hvel hL2
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hκb
  obtain ⟨C,hC,NC,hc⟩ := htr κ hκ hκb
  refine ⟨C/θ,1/12,by positivity,by norm_num,NC,?_⟩
  intro ρ hρ N hN0 hN
  let G := commonLevel g s a ρ A T N (Mstar κ N)
  have hstop := StopProofs.stopTime_facts_proof g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ hρ.density N hN A hA
  have hGm : MeasurableSet G := measurableSet_lt measurable_const (hstop.2.2.2.1 _)
  letI := (FlowProofs.laws_probability_proof g hg s β Cρ hβ hCρ ρ hρ N hN).1
  let f := fun (t : ℝ) (Z : Config g N)=>Yforce g ρ 0 (configPos (liveFlow g s t Z))
  let m := ∫ X,Yforce g ρ (q N) X ∂(Measure.pi fun _ : Fin N=>mu g ρ)
  have hX : Measurable (configPos : Config g N→Fin N→Position g) := measurable_pi_iff.mpr fun i=>(measurable_pi_apply i).fst
  have hf : Measurable (Function.uncurry f) :=
    (Yforce_meas_all g hg Cρ hCρ ρ hρ.density N 0).comp (hX.comp (FlowProofs.flow_measurable_proof g hg s N hN).2.1)
  have hn : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  let b := θ*T*(N:ℝ)^(-(1/3:ℝ))
  have hb : 0<b := by unfold b;positivity
  refine (time_markov_bound (initialLaw g β ρ N) G hGm T m b (C*(N:ℝ)^(-(5/12:ℝ))) hT hb (by positivity) f hf
    (hc ρ hρ N hN0 hN)).trans_eq ?_
  congr 1
  unfold b
  have hpow : (N:ℝ)^(-(5/12:ℝ))/(N:ℝ)^(-(1/3:ℝ))=(N:ℝ)^(-(1/12:ℝ)) := by
    rw [div_eq_mul_inv,←Real.rpow_neg hn.le,←Real.rpow_add hn]
    norm_num
  calc
    _ = C/θ*((N:ℝ)^(-(5/12:ℝ))/(N:ℝ)^(-(1/3:ℝ))) := by
      have hne : (N:ℝ)^(-(1/3:ℝ))≠0 := by positivity
      field_simp
    _ = _ := by rw [hpow]

end ThermalChaos.PathsProofs
