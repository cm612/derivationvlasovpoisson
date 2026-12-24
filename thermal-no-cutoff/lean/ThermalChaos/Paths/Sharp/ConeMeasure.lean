module
public import ThermalChaos.Paths.Sharp.ConeGeometry

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

noncomputable def sharpCenter : Pos := WithLp.toLp 2 (fun _ : Fin 3=>(1/2:ℝ))

theorem sharp_center_domain (g : Geometry) (z : Pos) (hz : ‖z-sharpCenter‖<1/2) :
    z∈positionDomain g := by
  cases g with
  | trap w=>exact mem_univ _
  | torus =>
    change ∀ i : Fin 3,0≤z i∧z i<1
    intro i
    have h := (sharp_coord_abs_le_norm (z-sharpCenter) i).trans_lt hz
    change |z i-1/2|<1/2 at h
    have hh := abs_lt.mp h
    constructor <;> linarith

theorem sharp_ball_position_volume (g : Geometry) (x : Pos) (r : ℝ) (hr : 0<r)
    (hsub : Metric.ball x r⊆positionDomain g) :
    positionMeasure g {y : Position g|y.val∈Metric.ball x r} =
      ENNReal.ofReal (r^3*(volume (Metric.ball (0:Pos) 1)).toReal) := by
  let S := {y : Position g|y.val∈Metric.ball x r}
  have hs : MeasurableSet S := measurable_subtype_coe measurableSet_ball
  have he : (Subtype.val : Position g→Pos) '' S=Metric.ball x r := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩;exact hy
    · intro hz;exact ⟨⟨z,hsub hz⟩,hz,rfl⟩
  change positionMeasure g S=_
  rw [positionMeasure,Measure.comap_apply _ Subtype.val_injective
    (fun s hs=>((MeasurableEmbedding.subtypeVal (EquilibriumProofs.positionDomain_measurableSet g)).measurableSet_image).2 hs)
    _ hs,he,Measure.addHaar_ball_of_pos _ x hr,finrank_euclideanSpace_fin,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem sharp_mu_upper (g : Geometry) (Cρ : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g Cρ ρ) (S : Set (Position g)) (hS : MeasurableSet S) :
    mu g ρ S≤ENNReal.ofReal Cρ*positionMeasure g S := by
  rw [mu,withDensity_apply _ hS,←Measure.restrict_apply_univ (μ:=positionMeasure g) (s:=S)]
  rw [←lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hρ.2.1] with x hx
  exact ENNReal.ofReal_le_ofReal hx.2

theorem sharp_ball_volume_pos : 0<(volume (Metric.ball (0:Pos) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne

theorem sharp_small_displacement (g : Geometry) (x y : Pos) (hx : ‖x-y‖<1/2) :
    distance g x y=‖x-y‖ := by
  have he : distance g x y=distance g (x-y) 0 := by cases g <;> simp [distance]
  rw [he,sharp_distance_small g _ hx]

noncomputable def sharpDirection : Pos := EuclideanSpace.single (0 : Fin 3) (1:ℝ)

theorem sharpDirection_norm : ‖sharpDirection‖=1 := by simp [sharpDirection]

theorem sharpDirection_coord : sharpDirection 0=1 := by simp [sharpDirection]

theorem sharp_opposite_ball (b θ : ℝ) (hb : 0<b) (hθ : 0<θ) (hθ' : θ≤1/4)
    (x y z : Pos)
    (hy : ‖y-(x-b • sharpDirection)‖<θ*b)
    (hz : ‖z-(x+b • sharpDirection)‖<θ*b) :
    b/2≤(x-y) 0 ∧ (x-z) 0≤ -(b/2) ∧ ‖x-y‖≤2*b ∧ ‖x-z‖≤2*b := by
  have hyn : ‖y-(x-b • sharpDirection)‖<b/4 := hy.trans_le (by nlinarith)
  have hzn : ‖z-(x+b • sharpDirection)‖<b/4 := hz.trans_le (by nlinarith)
  have hyc := (sharp_coord_abs_le_norm (y-(x-b • sharpDirection)) 0).trans_lt hyn
  have hzc := (sharp_coord_abs_le_norm (z-(x+b • sharpDirection)) 0).trans_lt hzn
  change |y 0-(x 0-b*sharpDirection 0)|<b/4 at hyc
  change |z 0-(x 0+b*sharpDirection 0)|<b/4 at hzc
  rw [sharpDirection_coord] at hyc hzc
  have hyc' := abs_lt.mp hyc
  have hzc' := abs_lt.mp hzc
  refine ⟨?_,?_,?_,?_⟩
  · change b/2≤x 0-y 0;linarith
  · change x 0-z 0≤ -(b/2);linarith
  · have he : x-y=b • sharpDirection-(y-(x-b • sharpDirection)) := by abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,sharpDirection_norm,Real.norm_of_nonneg hb.le,mul_one]
    linarith
  · have he : x-z=-(b • sharpDirection)-(z-(x+b • sharpDirection)) := by abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_smul,sharpDirection_norm,Real.norm_of_nonneg hb.le,mul_one]
    linarith

end ThermalChaos.PathsProofs
