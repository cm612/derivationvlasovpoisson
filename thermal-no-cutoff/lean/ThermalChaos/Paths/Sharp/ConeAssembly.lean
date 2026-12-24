module
public import ThermalChaos.Paths.Sharp.ConeMeasure
public import ThermalChaos.Paths.Empirical.Assembly

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem sharp_cone_data (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) : SharpConeData g s β Cρ := by
  let R₀ := ‖sharpCenter‖+1
  have hR₀ : 0<R₀ := by unfold R₀;positivity
  obtain ⟨a,ha,hμ⟩ := mu_lower_on_ball g hg s β Cρ R₀ hβ hCρ hR₀
  obtain ⟨R,K,hR,hR2,hK,hforce⟩ := sharp_local_force g hg
  let W := (volume (Metric.ball (0:Pos) 1)).toReal
  have hW : 0<W := sharp_ball_volume_pos
  let θ := min (1/4) (1/(4*(1+Cρ*W)))
  have hθ : 0<θ := lt_min (by norm_num) (by positivity)
  have hθ4 : θ≤1/4 := min_le_left _ _
  have hθ1 : θ≤1 := hθ4.trans (by norm_num)
  have hθsmall : 2*Cρ*W*θ^3≤1/2 := by
    have h := (le_div_iff₀ (by positivity : 0<4*(1+Cρ*W))).mp (min_le_right (1/4:ℝ) (1/(4*(1+Cρ*W))))
    change θ*(4*(1+Cρ*W))≤1 at h
    have hθ3 : θ^3≤θ := by nlinarith [mul_nonneg hθ.le (mul_nonneg hθ.le (sub_nonneg.mpr hθ1))]
    nlinarith [mul_le_mul_of_nonneg_left hθ3 (show 0≤Cρ*W by positivity)]
  let δ := min (R/4) (min (1/8) (1/(32*(1+K))))
  have hδ : 0<δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  obtain ⟨N₀,hN₀⟩ := eventual_pow_small 1 (1/3) δ (by norm_num) (by norm_num) hδ
  refine ⟨a*((1/8:ℝ)^3*W),1/16,a*(θ^3*W),by positivity,by norm_num,by positivity,N₀,?_⟩
  intro ρ hρ N hN0 hN
  let b := (N:ℝ)^(-(1/3:ℝ))
  let Q := q N
  obtain ⟨hb,hb1,hbQ⟩ := force_scale N hN
  have hQb : b^3=Q := hbQ
  have hbδ : b≤δ := by simpa only [one_mul] using hN₀ N hN0 hN
  have hb8 : b≤1/8 := hbδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbR : 2*b<R := by
    have hh := hbδ.trans (min_le_left _ _)
    linarith
  have hbK : K*b^2≤1/32 := by
    have hh := hbδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (le_div_iff₀ (by positivity : 0<32*(1+K))).mp hh
    have hbb : b^2≤b := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb1)]
    nlinarith [mul_le_mul_of_nonneg_left hbb hK.le]
  have hbhalf : Q≤b/2 := by
    rw [←hQb]
    nlinarith [mul_nonneg hb.le (mul_nonneg hb.le (sub_nonneg.mpr hb8))]
  let S := {x : Position g|x.val∈Metric.ball sharpCenter (1/8)}
  have hS : MeasurableSet S := measurable_subtype_coe measurableSet_ball
  have hSsub : Metric.ball sharpCenter (1/8)⊆positionDomain g := fun z hz=>
    sharp_center_domain g z ((Metric.mem_ball.mp hz).trans (by norm_num))
  have hSnorm : ∀ x∈S,‖x.val‖≤R₀ := by
    intro x hx
    change x.val ∈ Metric.ball sharpCenter (1/8) at hx
    have hh : ‖x.val-sharpCenter‖<1/8 := Metric.mem_ball.mp hx
    have he : x.val=(x.val-sharpCenter)+sharpCenter := by abel
    unfold R₀
    calc
      _=‖(x.val-sharpCenter)+sharpCenter‖ := congrArg norm he
      _≤‖x.val-sharpCenter‖+‖sharpCenter‖ := norm_add_le _ _
      _≤_ := by linarith
  have hSm := hμ ρ hρ S hS hSnorm
  change ENNReal.ofReal a*positionMeasure g {y : Position g|y.val∈Metric.ball sharpCenter (1/8)}≤mu g ρ S at hSm
  rw [sharp_ball_position_volume g _ _ (by norm_num) hSsub,←ENNReal.ofReal_mul ha.le] at hSm
  refine ⟨S,hS,hSm,?_⟩
  intro x hx
  let y₀ := x.val-b • sharpDirection
  let z₀ := x.val+b • sharpDirection
  let U := {y : Position g|y.val∈Metric.ball y₀ (θ*b)}
  let V := {z : Position g|z.val∈Metric.ball z₀ (θ*b)}
  have hU : MeasurableSet U := measurable_subtype_coe measurableSet_ball
  have hV : MeasurableSet V := measurable_subtype_coe measurableSet_ball
  have hr : 0<θ*b := by positivity
  change x.val ∈ Metric.ball sharpCenter (1/8) at hx
  have hx0 : ‖x.val-sharpCenter‖<1/8 := Metric.mem_ball.mp hx
  have hdist (v : Pos) (hv : v∈Metric.ball y₀ (θ*b)∨v∈Metric.ball z₀ (θ*b)) : ‖v-sharpCenter‖<1/2 := by
    have hcent : ‖y₀-sharpCenter‖≤‖x.val-sharpCenter‖+b := by
      have he : y₀-sharpCenter=x.val-sharpCenter-b • sharpDirection := by unfold y₀;abel
      rw [he]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,sharpDirection_norm,Real.norm_of_nonneg hb.le,mul_one])
    have hcent' : ‖z₀-sharpCenter‖≤‖x.val-sharpCenter‖+b := by
      have he : z₀-sharpCenter=x.val-sharpCenter+b • sharpDirection := by unfold z₀;abel
      rw [he]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul,sharpDirection_norm,Real.norm_of_nonneg hb.le,mul_one])
    rcases hv with hv|hv
    · have hh : ‖v-y₀‖<θ*b := Metric.mem_ball.mp hv
      have he : v-sharpCenter=(v-y₀)+(y₀-sharpCenter) := by abel
      rw [he]
      have hh' := norm_add_le (v-y₀) (y₀-sharpCenter)
      nlinarith [mul_le_mul_of_nonneg_right hθ4 hb.le]
    · have hh : ‖v-z₀‖<θ*b := Metric.mem_ball.mp hv
      have he : v-sharpCenter=(v-z₀)+(z₀-sharpCenter) := by abel
      rw [he]
      have hh' := norm_add_le (v-z₀) (z₀-sharpCenter)
      nlinarith [mul_le_mul_of_nonneg_right hθ4 hb.le]
  have hUsub : Metric.ball y₀ (θ*b)⊆positionDomain g := fun v hv=>sharp_center_domain g v (hdist v (Or.inl hv))
  have hVsub : Metric.ball z₀ (θ*b)⊆positionDomain g := fun v hv=>sharp_center_domain g v (hdist v (Or.inr hv))
  have hnrm (v : Pos) (hv : v∈Metric.ball y₀ (θ*b)∨v∈Metric.ball z₀ (θ*b)) : ‖v‖≤R₀ := by
    have hh := hdist v hv
    have he : v=(v-sharpCenter)+sharpCenter := by abel
    unfold R₀
    rw [he]
    linarith [norm_add_le (v-sharpCenter) sharpCenter]
  have hUvol : positionMeasure g U=ENNReal.ofReal ((θ*b)^3*W) := sharp_ball_position_volume g _ _ hr hUsub
  have hVvol : positionMeasure g V=ENNReal.ofReal ((θ*b)^3*W) := sharp_ball_position_volume g _ _ hr hVsub
  have hUlow := hμ ρ hρ U hU (fun y hy=>hnrm y.val (Or.inl hy))
  have hVlow := hμ ρ hρ V hV (fun z hz=>hnrm z.val (Or.inr hz))
  rw [hUvol,←ENNReal.ofReal_mul ha.le] at hUlow
  rw [hVvol,←ENNReal.ofReal_mul ha.le] at hVlow
  have he : a*((θ*b)^3*W)=a*(θ^3*W)*Q := by rw [←hQb];ring
  rw [he] at hUlow hVlow
  refine ⟨U,V,hU,hV,hUlow,hVlow,?_ ,?_⟩
  · calc
      _≤mu g ρ U+mu g ρ V := measure_union_le _ _
      _≤ENNReal.ofReal Cρ*positionMeasure g U+ENNReal.ofReal Cρ*positionMeasure g V :=
        add_le_add (sharp_mu_upper g Cρ ρ hρ.density U hU) (sharp_mu_upper g Cρ ρ hρ.density V hV)
      _≤_ := by
        rw [hUvol,hVvol,←ENNReal.ofReal_mul hCρ.le,←ENNReal.ofReal_add (by positivity) (by positivity),←hbQ]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_right hθsmall (pow_nonneg hb.le 3)]
  · intro y hy z hz
    change y.val∈Metric.ball y₀ (θ*b) at hy
    have hy' : ‖y.val-(x.val-b • sharpDirection)‖<θ*b := Metric.mem_ball.mp hy
    change z.val∈Metric.ball z₀ (θ*b) at hz
    have hz' : ‖z.val-(x.val+b • sharpDirection)‖<θ*b := Metric.mem_ball.mp hz
    obtain ⟨hcy,hcz,hny,hnz⟩ := sharp_opposite_ball b θ hb hθ hθ4 x.val y.val z.val hy' hz'
    have hdY : Q≤distance g x.val y.val := by
      rw [sharp_small_displacement g _ _ (by linarith)]
      exact hbhalf.trans (hcy.trans ((le_abs_self _).trans (sharp_coord_abs_le_norm _ 0)))
    have hdZ : Q≤distance g x.val z.val := by
      rw [sharp_small_displacement g _ _ (by linarith)]
      exact hbhalf.trans ((by linarith : b/2≤ -(x.val-z.val) 0).trans ((neg_le_abs _).trans (sharp_coord_abs_le_norm _ 0)))
    change (1/16:ℝ)*b≤‖Q • forceKernel g Q x y-Q • forceKernel g Q x z‖
    unfold forceKernel
    rw [if_pos hdY,if_pos hdZ,←hQb]
    have hh := sharp_separation g R K b hb hforce hbR hbK (x.val-y.val) (x.val-z.val) hny hnz hcy hcz
    linarith

theorem force_mean_lower_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) : ForceMeanLower g s β Cρ :=
  force_mean_lower_of_cones g s β Cρ hCρ (sharp_cone_data g hg s β Cρ hβ hCρ)

end ThermalChaos.PathsProofs
