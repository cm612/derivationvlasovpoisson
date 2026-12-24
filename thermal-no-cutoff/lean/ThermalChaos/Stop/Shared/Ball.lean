module
public import ThermalChaos.Infra.Torus.Bounds
public import ThermalChaos.Setting.GeometryProofs

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos ThermalChaos.Torus GreenProofs MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 600000

noncomputable def ballPower (g : Geometry) (p b : ℝ) (z : Pos) : ℝ :=
  {z : Pos | distance g z 0≤b}.indicator (gcPositionPower g p) z

theorem ballPower_nonneg (g : Geometry) (p b : ℝ) (z : Pos) : 0≤ballPower g p b z := by
  unfold ballPower
  apply indicator_nonneg
  intro x hx
  unfold gcPositionPower
  cases g <;> unfold distance <;> positivity

theorem ballDistance_meas (g : Geometry) : Measurable (fun z : Pos=>distance g z 0) := by
  have he : gcPositionPower g (-1)=(fun z : Pos=>distance g z 0) := by
    funext z
    unfold gcPositionPower
    norm_num
  rw [←he]
  exact gc_positionPower_meas g (-1)

theorem ballPower_meas (g : Geometry) (p b : ℝ) : Measurable (ballPower g p b) := by
  unfold ballPower
  exact (gc_positionPower_meas g p).indicator (measurableSet_le (ballDistance_meas g) measurable_const)

theorem ballPower_torus_periodic (p b : ℝ) : Periodic (ballPower .torus p b) := by
  intro z k hk
  unfold ballPower
  have he := ga_distance_lattice_invariant z 0 k hk
  by_cases h : distance .torus z 0≤b
  · rw [indicator_of_mem (show distance .torus (z+k) 0≤b by rwa [he]),indicator_of_mem h,gc_positionPower_periodic p z k hk]
  · rw [indicator_of_notMem (show ¬distance .torus (z+k) 0≤b by rwa [he]),indicator_of_notMem h]

theorem ballPower_torus_row (p b : ℝ) (hp : p<3) (hb : 0<b) (x : Pos) :
    Integrable (fun y : Position .torus=>ballPower .torus p b (x-y.val)) (positionMeasure .torus) ∧
      (∫ y,ballPower .torus p b (x-y.val) ∂positionMeasure .torus) ≤
        4*Real.pi*(2*b)^(3-p)/(3-p) := by
  let F := ballPower .torus p b
  have hF : Periodic F := ballPower_torus_periodic p b
  have hI : IntegrableOn F cell :=
    (gc_power_torus_cell p hp).indicator (measurableSet_le (ballDistance_meas .torus) measurable_const)
  have hsum := gc_cell_translate hF hI x
  let G := fun y=>F (x+y)
  have hG : Periodic G := by intro y k hk; change F (x+(y+k))=F (x+y); rw [←add_assoc,hF _ _ hk]
  have hi := gb_cell_reflect_integrable hG (gc_cell_add_integrable hF hI x)
  have hmap : Integrable (fun y : Pos=>F (x-y)) ((volume : Measure Pos).restrict cell) := by
    change Integrable (fun y=>G (-y)) (volume.restrict cell) at hi
    simpa only [G,sub_eq_add_neg] using hi
  rw [←map_comap_subtypeVal unitCell_measurable,(MeasurableEmbedding.subtypeVal unitCell_measurable).integrable_map_iff] at hmap
  refine ⟨hmap,?_⟩
  rw [hsum]
  rw [unitCell_fundamental.setIntegral_eq centeredCell_fundamental
    (fun k y=>by change F ((k:Pos)+y)=F y; rw [add_comm]; exact hF y k k.2)]
  have hcen : IntegrableOn F centeredCell := (unitCell_fundamental.integrableOn_iff centeredCell_fundamental
    (fun k y=>by change F ((k:Pos)+y)=F y; rw [add_comm]; exact hF y k k.2)).mp hI
  let P := (Metric.ball (0:Pos) (2*b)).indicator (fun z=>‖z‖^(-p))
  have hP : Integrable P := (integrable_indicator_iff measurableSet_ball).mpr
    (CoulombCutoff.integrableOn_rpow_norm_ball hp (by positivity))
  have hP0 (z : Pos) : 0≤P z := indicator_nonneg (fun y _=>Real.rpow_nonneg (norm_nonneg y) _) _
  have hle (z : Pos) (hz : z∈centeredCell) : F z≤P z := by
    have hdist : distance .torus z 0=‖z‖ := by simp [distance,gc_nearRep_centered z hz]
    by_cases h : distance .torus z 0≤b
    · have hzB : z∈Metric.ball (0:Pos) (2*b) := by rw [Metric.mem_ball,dist_zero_right,←hdist];linarith
      unfold F ballPower P
      rw [indicator_of_mem h,indicator_of_mem hzB]
      simp [gcPositionPower,hdist]
    · change ballPower .torus p b z≤P z
      rw [ballPower,indicator_of_notMem h]
      exact hP0 z
  calc
    _≤∫ z in centeredCell,P z := setIntegral_mono_on hcen hP.integrableOn centeredCell_measurable hle
    _≤∫ z,P z := integral_mono_measure Measure.restrict_le_self (ae_of_all _ hP0) hP
    _=_ := by unfold P; rw [integral_indicator measurableSet_ball,CoulombCutoff.integral_rpow_norm_ball hp (by positivity)]

theorem ballPower_trap_row (w p b : ℝ) (hp : p<3) (hb : 0<b) (x : Pos) :
    Integrable (fun y : Position (.trap w)=>ballPower (.trap w) p b (x-y.val)) (positionMeasure (.trap w)) ∧
      (∫ y,ballPower (.trap w) p b (x-y.val) ∂positionMeasure (.trap w)) ≤
        4*Real.pi*(2*b)^(3-p)/(3-p) := by
  let F := ballPower (.trap w) p b
  let P := (Metric.ball (0:Pos) (2*b)).indicator (fun z=>‖z‖^(-p))
  have hP : Integrable P := (integrable_indicator_iff measurableSet_ball).mpr
    (CoulombCutoff.integrableOn_rpow_norm_ball hp (by positivity))
  have hP0 (z : Pos) : 0≤P z := indicator_nonneg (fun y _=>Real.rpow_nonneg (norm_nonneg y) _) _
  have hle (z : Pos) : F z≤P z := by
    have hdist : distance (.trap w) z 0=‖z‖ := by simp [distance]
    by_cases h : distance (.trap w) z 0≤b
    · have hzB : z∈Metric.ball (0:Pos) (2*b) := by rw [Metric.mem_ball,dist_zero_right,←hdist];linarith
      unfold F ballPower P
      rw [indicator_of_mem h,indicator_of_mem hzB]
      simp [gcPositionPower,hdist]
    · change ballPower (.trap w) p b z≤P z
      rw [ballPower,indicator_of_notMem h]
      exact hP0 z
  have hF : Integrable F := hP.mono' (ballPower_meas _ _ _).aestronglyMeasurable
    (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (ballPower_nonneg _ _ _ _)];exact hle z)
  have hmp : MeasurePreserving (fun y : Pos=>x-y) volume volume :=
    (measurePreserving_add_left (volume : Measure Pos) x).comp (Measure.measurePreserving_neg volume)
  have hE : MeasurableEmbedding (fun y : Pos=>x-y) :=
    (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.neg Pos).measurableEmbedding
  have hI := hmp.integrable_comp_of_integrable hF
  have hJ := hmp.integral_comp hE F
  have hmap := map_comap_subtypeVal (MeasurableSet.univ : MeasurableSet (univ : Set Pos)) (μ:=volume)
  rw [Measure.restrict_univ] at hmap
  change Integrable (fun y : ↥(univ : Set Pos)=>F (x-y.val)) (volume.comap Subtype.val) ∧
    (∫ y : ↥(univ : Set Pos),F (x-y.val) ∂volume.comap Subtype.val) ≤ _
  have hm := MeasurableEmbedding.subtypeVal (MeasurableSet.univ : MeasurableSet (univ : Set Pos))
  refine ⟨?_,?_⟩
  · rw [←hmap,hm.integrable_map_iff] at hI
    exact hI
  · have he := hm.integral_map (μ:=(volume : Measure Pos).comap (Subtype.val : ↥(univ : Set Pos)→Pos)) (fun y=>F (x-y))
    rw [hmap] at he
    rw [←he,hJ]
    refine (integral_mono hF hP hle).trans_eq ?_
    unfold P
    rw [integral_indicator measurableSet_ball,CoulombCutoff.integral_rpow_norm_ball hp (by positivity)]

theorem ball_integral (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp3 : p < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ b : ℝ, 0 < b → b ≤ 1/2 →
      ∀ x : Position g,
        ∫⁻ y, Set.indicator {y : Position g | distance g x.val y.val ≤ b}
          (fun y => ENNReal.ofReal (distance g x.val y.val ^ (-p))) y ∂mu g ρ ≤
          ENNReal.ofReal (C * b ^ (3 - p)) := by
  let C := Cρ*(4*Real.pi*2^(3-p)/(3-p))
  refine ⟨C,by unfold C; positivity,?_⟩
  intro ρ hρ b hb hb' x
  let F := fun y : Position g=>ballPower g p b (x.val-y.val)
  have hF0 (y : Position g) : 0≤F y := ballPower_nonneg _ _ _ _
  have hFm : Measurable F := (ballPower_meas g p b).comp (measurable_const.sub measurable_subtype_coe)
  have hI : Integrable F (positionMeasure g) ∧
      (∫ y,F y ∂positionMeasure g)≤4*Real.pi*(2*b)^(3-p)/(3-p) := by
    cases g with
    | torus => exact ballPower_torus_row p b hp3 hb x.val
    | trap w => exact ballPower_trap_row w p b hp3 hb x.val
  have he (y : Position g) : Set.indicator {y : Position g | distance g x.val y.val≤b}
      (fun y=>ENNReal.ofReal (distance g x.val y.val^(-p))) y=ENNReal.ofReal (F y) := by
    have hd : distance g (x.val-y.val) 0=distance g x.val y.val := by cases g <;> simp [distance]
    unfold F ballPower gcPositionPower
    by_cases h : distance g x.val y.val≤b
    · rw [indicator_of_mem h,indicator_of_mem (show distance g (x.val-y.val) 0≤b by rwa [hd]),hd]
    · rw [indicator_of_notMem h,indicator_of_notMem (show ¬distance g (x.val-y.val) 0≤b by rwa [hd]),ENNReal.ofReal_zero]
  simp_rw [he]
  rw [mu,lintegral_withDensity_eq_lintegral_mul _ hρ.1.ennreal_ofReal hFm.ennreal_ofReal]
  calc
    _≤∫⁻ y,ENNReal.ofReal Cρ*ENNReal.ofReal (F y) ∂positionMeasure g := by
      apply lintegral_mono_ae
      filter_upwards [hρ.2.1] with y hy
      change ENNReal.ofReal (ρ y)*ENNReal.ofReal (F y) ≤ ENNReal.ofReal Cρ*ENNReal.ofReal (F y)
      gcongr; exact hy.2
    _=ENNReal.ofReal Cρ*ENNReal.ofReal (∫ y,F y ∂positionMeasure g) := by
      rw [lintegral_const_mul _ hFm.ennreal_ofReal,←ofReal_integral_eq_lintegral_ofReal hI.1 (ae_of_all _ hF0)]
    _≤ENNReal.ofReal Cρ*ENNReal.ofReal (4*Real.pi*(2*b)^(3-p)/(3-p)) :=
      by gcongr; exact hI.2
    _=_ := by rw [←ENNReal.ofReal_mul hCρ.le,Real.mul_rpow (by norm_num : (0:ℝ)≤2) hb.le];congr 1;unfold C;ring

end ThermalChaos.StopProofs
