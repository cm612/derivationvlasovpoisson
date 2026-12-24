module
public import ThermalChaos.Paths.Force.Moments
public import ThermalChaos.Stop.Shared.MarkPairBound

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem near_power_two (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ C : ℝ,0<C ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ b>0,∀ x : Position g,
      ∫⁻ y,{y : Position g|distance g x.val y.val≤b}.indicator
        (fun y=>ENNReal.ofReal (distance g x.val y.val^(-2:ℝ))) y ∂mu g ρ≤ENNReal.ofReal (C*b) := by
  obtain ⟨C,hC,hb⟩ := StopProofs.ball_integral g hg Cρ hCρ 2 (by norm_num) (by norm_num)
  obtain ⟨D,hD,hrow⟩ := EquilibriumProofs.eb_row_pt g hg 2 (by norm_num) (by norm_num) Cρ hCρ
  refine ⟨max C (2*D),hC.trans_le (le_max_left _ _),?_⟩
  intro ρ hρ b hb0 x
  by_cases h : b≤1/2
  · have hh := hb ρ hρ b hb0 h x
    have he : b^((3:ℝ)-2)=b := by norm_num
    rw [he] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hb0.le))
  · obtain ⟨hI,hbnd⟩ := hrow ρ hρ x.val
    have he (y : Position g) : distance g (x.val-y.val) 0=distance g x.val y.val := by cases g <;> simp [distance]
    simp_rw [he] at hI hbnd
    have hnn (y : Position g) : 0≤distance g x.val y.val^(-2:ℝ) := by cases g <;> unfold distance <;> positivity
    calc
      _≤∫⁻ y,ENNReal.ofReal (distance g x.val y.val^(-2:ℝ)) ∂mu g ρ :=
        by
          apply lintegral_mono
          intro y
          exact indicator_le_self' (fun _ _=>zero_le) y
      _=ENNReal.ofReal (∫ y,distance g x.val y.val^(-2:ℝ) ∂mu g ρ) :=
        (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hnn)).symm
      _≤ENNReal.ofReal D := ENNReal.ofReal_le_ofReal hbnd
      _≤_ := by
        apply ENNReal.ofReal_le_ofReal
        have hh : 1/2≤b := le_of_not_ge h
        exact (show D≤2*D*b by nlinarith).trans (mul_le_mul_of_nonneg_right (le_max_right C (2*D)) hb0.le)

noncomputable def nearForce (g : Geometry) (d b : ℝ) (x y : Position g) : ℝ :=
  if d≤distance g x.val y.val ∧ distance g x.val y.val<b then ‖gradient (green g) (x.val-y.val)‖ else 0

theorem nearForce_nonneg (g : Geometry) (d b : ℝ) (x y : Position g) : 0≤nearForce g d b x y := by unfold nearForce;split <;> positivity

theorem nearForce_meas (g : Geometry) (d b : ℝ) : Measurable (Function.uncurry (nearForce g d b)) := by
  let r := fun z : Position g×Position g=>distance g z.1.val z.2.val
  have hr : Measurable r := force_distance_meas g
  have hm : Measurable (fun z : Position g×Position g=>gradient (green g) (z.1.val-z.2.val)) :=
    (FlowProofs.fe_gradient_meas _).comp ((measurable_subtype_coe.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd))
  exact Measurable.ite ((measurableSet_le measurable_const hr).inter (measurableSet_lt hr measurable_const)) hm.norm measurable_const

theorem nearForce_row (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ C : ℝ,0<C ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ d>0,∀ b>0,b≤1→∀ x : Position g,
      ∫⁻ y,ENNReal.ofReal (nearForce g d b x y) ∂mu g ρ≤ENNReal.ofReal (C*b) := by
  obtain ⟨K,hK,hk⟩ := force_green_norm g hg
  obtain ⟨B,hB,hb⟩ := force_ball_mass g hg Cρ hCρ
  obtain ⟨D,hD,hd⟩ := near_power_two g hg Cρ hCρ
  refine ⟨K*(B+D),by positivity,?_⟩
  intro ρ hρ d hd0 b hb0 hb1 x
  let r := fun y : Position g=>distance g x.val y.val
  let S := {y : Position g|r y≤b}
  let F := S.indicator (fun _=>1:Position g→ℝ≥0∞)
  let H := S.indicator (fun y=>ENNReal.ofReal (r y^(-2:ℝ)))
  have hr : Measurable r := rowDistance_meas g x
  have hS : MeasurableSet S := measurableSet_le hr measurable_const
  have hF : Measurable F := measurable_const.indicator hS
  have hH : Measurable H := (hr.pow_const _).ennreal_ofReal.indicator hS
  calc
    _≤∫⁻ y,ENNReal.ofReal K*(F y+H y) ∂mu g ρ := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (nearForce g d b x y)≤_
      unfold nearForce
      by_cases h : d≤r y∧r y<b
      · rw [if_pos h]
        have hnn : 0≤r y := hd0.le.trans h.1
        change _≤ENNReal.ofReal K*(S.indicator _ y+S.indicator _ y)
        rw [indicator_of_mem h.2.le,indicator_of_mem h.2.le,←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg hnn _),←ENNReal.ofReal_mul hK.le]
        exact ENNReal.ofReal_le_ofReal (hk _ _ (hd0.trans_le h.1))
      · rw [if_neg h,ENNReal.ofReal_zero];exact zero_le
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

end ThermalChaos.PathsProofs
