module
public import ThermalChaos.Paths.Force.FarMoments
public import ThermalChaos.Paths.Force.NearAssembly

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem far_bias (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ C : ℝ, 0<C ∧ ∀ ρ, probabilityDensity g Cρ ρ → ∀ b>0,b≤1 → ∀ x : Position g,
      ‖(∫ y,forceKernel g b x y ∂mu g ρ)-gradient (potential g ρ) x.val‖≤C*b := by
  obtain ⟨K,hK,hk⟩ := force_green_norm g hg
  obtain ⟨B,hB,hb⟩ := force_ball_mass g hg Cρ hCρ
  obtain ⟨D,hD,hd⟩ := near_power_two g hg Cρ hCρ
  refine ⟨K*(B+D),by positivity,?_⟩
  intro ρ hρ b hb0 hb1 x
  let r := fun y : Position g=>distance g x.val y.val
  let S := {y : Position g|r y≤b}
  let F := S.indicator (fun _=>1:Position g→ℝ≥0∞)
  let H := S.indicator (fun y=>ENNReal.ofReal (r y^(-2:ℝ)))
  have hr : Measurable r := rowDistance_meas g x
  have hS : MeasurableSet S := measurableSet_le hr measurable_const
  have hF : Measurable F := measurable_const.indicator hS
  have hH : Measurable H := (hr.pow_const _).ennreal_ofReal.indicator hS
  let G := fun y : Position g=>gradient (green g) (x.val-y.val)
  let J := fun y=>forceKernel g b x y-G y
  have hG : Integrable G (mu g ρ) := EquilibriumProofs.eb_int_grad g hg Cρ hCρ ρ hρ x.val
  obtain ⟨M,hM,hm⟩ := forceKernel_moments g hg Cρ hCρ
  have hJ : Integrable J (mu g ρ) := (hm ρ hρ b hb0 hb1 x).1.sub hG
  rw [(gradPotential_eq g hg Cρ hCρ ρ hρ x.val).gradient,←integral_sub (hm ρ hρ b hb0 hb1 x).1 hG]
  apply (norm_integral_le_integral_norm J).trans
  have hh : ∫⁻ y,ENNReal.ofReal ‖J y‖ ∂mu g ρ≤ENNReal.ofReal (K*(B+D)*b) := by
    calc
      _≤∫⁻ y,ENNReal.ofReal K*(F y+H y) ∂mu g ρ := by
        apply lintegral_mono_ae
        filter_upwards [EquilibriumProofs.eb_ae_mu g ρ ((fun s => x.val-s) '' singularSet g)
          (((EquilibriumProofs.eb_sing_countable g).image _).measure_zero volume)] with y hy
        have hn : x.val-y.val ∉ singularSet g := fun h=>hy ⟨x.val-y.val,h,by abel⟩
        obtain ⟨_,_,_,_,_,_,_,hz,_,_⟩ := GreenProofs.geometry_facts_proof
        have hpos : 0<r y := lt_of_le_of_ne ((hz g x.val y.val).1) (Ne.symm (fun h=>hn ((hz g x.val y.val).2.2.mp h)))
        change ENNReal.ofReal ‖J y‖≤_
        unfold J forceKernel G
        by_cases h : b≤r y
        · rw [if_pos h,sub_self,norm_zero,ENNReal.ofReal_zero];exact zero_le
        · rw [if_neg h,zero_sub,norm_neg]
          have hlt : r y<b := lt_of_not_ge h
          change _≤ENNReal.ofReal K*(S.indicator _ y+S.indicator _ y)
          rw [indicator_of_mem hlt.le,indicator_of_mem hlt.le,←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hpos.le _),←ENNReal.ofReal_mul hK.le]
          exact ENNReal.ofReal_le_ofReal (hk _ _ hpos)
      _=ENNReal.ofReal K*((∫⁻ y,F y ∂mu g ρ)+(∫⁻ y,H y ∂mu g ρ)) := by
        have he : Measurable (fun y=>F y+H y) := hF.add hH
        rw [lintegral_const_mul _ he]
        exact congrArg (fun v : ℝ≥0∞=>ENNReal.ofReal K*v) (lintegral_add_left hF H)
      _≤ENNReal.ofReal K*(ENNReal.ofReal (B*b^3)+ENNReal.ofReal (D*b)) := by
        gcongr
        · unfold F
          rw [lintegral_indicator_const hS,one_mul]
          exact hb ρ hρ b hb0 x
        · exact hd ρ hρ b hb0 x
      _≤_ := by
        rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul hK.le]
        apply ENNReal.ofReal_le_ofReal
        have hcube : b^3≤b := by nlinarith [mul_nonneg hb0.le (mul_nonneg hb0.le (sub_nonneg.mpr hb1))]
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube hB.le) hK.le]
  rw [←ofReal_integral_eq_lintegral_ofReal hJ.norm (ae_of_all _ fun y=>norm_nonneg _)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

end ThermalChaos.PathsProofs
