module
public import ThermalChaos.Infra.Torus.SplitSmooth
public import ThermalChaos.Infra.Torus.Unfold
public import ThermalChaos.Setting.GeometryProofs

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set
open scoped Topology ENNReal

theorem ge_smooth_radial_trap (a : ℝ) (ha : 0 < a) (x y : Pos) (hxy : ‖x‖ = ‖y‖) :
    smoothGreen (.trap 1) a x = smoothGreen (.trap 1) a y := by
  obtain ⟨hc,hn,hr,hz,hcomp,hm⟩ := gd_nu_facts a ha
  let R := (ℝ ∙ (x-y))ᗮ.reflection
  have hR : R x = y := Submodule.reflection_sub hxy
  have hmp := R.measurePreserving
  have he : (fun z => ‖y-R z‖⁻¹*nu a (R z)) = fun z => ‖x-z‖⁻¹*nu a z := by
    funext z
    rw [← hR,← map_sub,R.norm_map,hr _ _ (R.norm_map _)]
  have hh := hmp.integral_comp R.toHomeomorph.measurableEmbedding (fun z => ‖y-z‖⁻¹*nu a z)
  rw [he] at hh
  exact hh

theorem ge_euclidH_radial (a : ℝ) (ha : 0 < a) (x y : Pos) (hxy : ‖x‖=‖y‖) :
    euclidH a x = euclidH a y := by
  have he : x=0 ↔ y=0 := by
    rw [← norm_eq_zero (a:=x),← norm_eq_zero (a:=y),hxy]
  by_cases hx : x=0
  · simp [euclidH,hx,he.mp hx]
  · have hy : y ≠ 0 := fun h => hx (he.mpr h)
    simp only [euclidH,if_neg hx,if_neg hy,invRadius,hxy,ge_smooth_radial_trap a ha x y hxy]

theorem ge_euclidH_measurable (a : ℝ) (ha : 0 < a) : Measurable (euclidH a) := by
  unfold euclidH invRadius
  exact Measurable.ite (measurableSet_singleton _) measurable_const
    (continuous_norm.measurable.inv.sub (ge_smooth (.trap 1) (by norm_num [ValidGeometry]) a ha).continuous.measurable)

theorem ge_intVec_neg (k : Fin 3 → ℤ) : intVec (-k) = -intVec k := by
  ext i
  simp [intVec,PiLp.neg_apply]

theorem ge_short_periodize (a : ℝ) (x : Pos) : shortGreen .torus a x = periodize (euclidH a) x := by
  rw [← gbu_per_eq_periodize]
  change (∑' k : Fin 3 → ℤ, euclidH a (x+intVec k)) = ∑' k : Fin 3 → ℤ, euclidH a (x-intVec k)
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq (fun k => euclidH a (x+intVec k))]
  apply tsum_congr
  intro k
  change euclidH a (x+intVec (-k)) = _
  rw [ge_intVec_neg,sub_eq_add_neg]

theorem ge_nearRep_centered (x : Pos) : nearRepresentative x ∈ centeredCell := by
  intro i
  change x i-(Int.floor (x i+1/2) : ℝ) ∈ Ico (-(1/2:ℝ)) (1/2)
  have h := Int.floor_le (x i+1/2)
  have h' := Int.lt_floor_add_one (x i+1/2)
  constructor <;> linarith

theorem ge_short_nearRep (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (x : Pos) :
    shortGreen .torus a x = euclidH a (nearRepresentative x) := by
  rw [ge_short_periodize]
  have hlat := (gc_nearRep x).1
  rw [← periodize_centered (euclidH a) (fun y hy => (gd_euclidH_facts a ha y).2.2 (by linarith)) (ge_nearRep_centered x)]
  have hh := periodize_periodic (euclidH a) (nearRepresentative x) (x-nearRepresentative x) hlat
  rw [show nearRepresentative x+(x-nearRepresentative x) = x by abel] at hh
  exact hh

theorem ge_smooth_even (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) (x : Pos) :
    smoothGreen g a (-x) = smoothGreen g a x := by
  obtain ⟨hc,hn,hr,hz,hcomp,hm⟩ := gd_nu_facts a ha
  obtain ⟨C,hC,hmeas,hs,hev,hb,hrows⟩ := green_bounds_proof g hg
  have hmp := Measure.measurePreserving_neg (volume : Measure Pos)
  have hEq : (fun y => green g (-x- -y)*nu a (-y)) = fun y => green g (x-y)*nu a y := by
    funext y
    rw [show -x- -y = -(x-y) by abel,hev,hr _ _ (norm_neg y)]
  unfold smoothGreen
  have hh := hmp.integral_comp (Homeomorph.neg Pos).measurableEmbedding (fun y => green g (-x-y)*nu a y)
  rw [hEq] at hh
  exact hh.symm

theorem ge_short_props (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) :
    Measurable (shortGreen g a) ∧ (∀ x, smoothGreen g a (-x) = smoothGreen g a x) ∧
      (∀ x, shortGreen g a (-x) = shortGreen g a x) ∧
      ∀ x, 0 ≤ shortGreen g a x ∧ shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2 * a ≤ distance g x 0 → shortGreen g a x = 0) := by
  refine ⟨?_,ge_smooth_even g hg a ha,?_,?_⟩
  · cases g
    · have he : shortGreen .torus a = euclidH a ∘ nearRepresentative := funext (ge_short_nearRep a ha ha')
      rw [he]
      exact (ge_euclidH_measurable a ha).comp gc_nearRep_measurable
    · exact ge_euclidH_measurable a ha
  · intro x
    cases g
    · rw [ge_short_nearRep a ha ha',ge_short_nearRep a ha ha']
      apply ge_euclidH_radial a ha
      have h := gf_symm .torus (-x) 0
      have he : ‖nearRepresentative (-x)‖ = ‖nearRepresentative x‖ := by
        simpa [distance] using h
      exact he
    · exact ge_euclidH_radial a ha _ _ (norm_neg x)
  · intro x
    cases g
    · rw [ge_short_nearRep a ha ha']
      simpa [distance,invRadius] using gd_euclidH_facts a ha (nearRepresentative x)
    · simpa [shortGreen,distance,invRadius] using gd_euclidH_facts a ha x

end ThermalChaos.GreenProofs
