module

public import RieszChaos.Estimates.MidDefs
public import Mathlib.Geometry.Euclidean.Volume.Measure

@[expose] public section

namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false

/-- The common velocity map is a small Lipschitz perturbation of the
identity on each fixed relative-velocity fibre. Its inverse is
2-Lipschitz on its image, giving an exact dimension-three volume cost. -/
theorem mid_near_identity_volume (δ : Pos→Pos) (hδ : LipschitzWith (1/2 : ℝ≥0) δ) :
    (volume : Measure Pos).map (fun v=>v+δ v)≤(8:ℝ≥0∞) • (volume : Measure Pos) := by
  let g := fun v : Pos=>v+δ v
  have hgm : Measurable g := measurable_id.add hδ.continuous.measurable
  have hanti (v w : Pos) : dist v w≤(2:ℝ)*dist (g v) (g w) := by
    have hd := hδ.dist_le_mul v w
    rw [dist_eq_norm,dist_eq_norm] at hd
    have he : v-w=(g v-g w)-(δ v-δ w) := by unfold g; abel
    have H := norm_sub_le (g v-g w) (δ v-δ w)
    rw [←he] at H
    rw [dist_eq_norm,dist_eq_norm]
    norm_num at hd
    linarith
  have hinj : Function.Injective g := by
    intro x y h
    exact dist_eq_zero.mp (le_antisymm ((hanti x y).trans (by simp [h])) dist_nonneg)
  let q := Function.invFun g
  have hl : Function.LeftInverse q g := Function.leftInverse_invFun hinj
  have hr (x : Pos) (hx : x∈Set.range g) : g (q x)=x := by
    obtain ⟨y,rfl⟩ := hx
    rw [hl y]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply hgm hS,Measure.smul_apply]
  have hsub : g ⁻¹' S ⊆ q '' (Set.range g∩S) := by
    intro w hw
    exact ⟨g w,⟨⟨w,rfl⟩,hw⟩,hl w⟩
  have hLip : LipschitzOnWith 2 q (Set.range g∩S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    change dist (q x) (q y)≤(2:ℝ)*dist x y
    exact (hanti (q x) (q y)).trans_eq (by rw [hr _ hx.1,hr _ hy.1])
  have H := hLip.hausdorffMeasure_image_le (d:=3) (by norm_num)
  rw [←EuclideanSpace.euclideanHausdorffMeasure_eq_volume 3]
  refine (measure_mono hsub).trans ?_
  simp only [Measure.euclideanHausdorffMeasure_def,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
  refine (mul_le_mul_right H _).trans ?_
  have hmono : (μH[3] : Measure Pos) (Set.range g ∩ S)≤(μH[3] : Measure Pos) S := measure_mono inter_subset_right
  norm_num at H ⊢
  ac_nf
  gcongr
  exact inter_subset_left


/-- The reference density need not be bounded below; a pointwise
density ratio on a near-identity fibre suffices for the weighted
change of variables. No independence of the impulse is assumed. -/
theorem mid_near_identity_weighted (δ : Pos→Pos) (hδ : LipschitzWith (1/2 : ℝ≥0) δ)
    (g H : Pos→ℝ≥0∞) (hg : Measurable g) (hH : Measurable H) (D : ℝ≥0∞)
    (hD : ∀ v,g v≤D*g (v+δ v)) :
    (∫⁻ v,H (v+δ v)*g v ∂volume)≤8*D*(∫⁻ v,H v*g v ∂volume) := by
  let F := fun v : Pos=>v+δ v
  have hFm : Measurable F := measurable_id.add hδ.continuous.measurable
  have hmHg : Measurable (fun v=>H v*g v) := hH.mul hg
  have hmD : Measurable (fun v=>D*(H v*g v)) := measurable_const.mul hmHg
  have he : (∫⁻ v,H (F v)*g v ∂volume)≤∫⁻ v,D*(H v*g v) ∂(volume.map F) := by
    rw [lintegral_map hmD hFm]
    apply lintegral_mono
    intro v
    calc
      H (F v)*g v≤H (F v)*(D*g (F v)) := mul_le_mul_right (hD v) _
      _ = _ := by ac_rfl
  refine he.trans ?_
  rw [lintegral_const_mul _ hmHg]
  have hm := mid_near_identity_volume δ hδ
  have HH := lintegral_mono' hm (le_refl (fun v=>H v*g v))
  rw [lintegral_smul_measure,smul_eq_mul] at HH
  exact (mul_le_mul_right HH D).trans_eq (by ac_rfl)

end RieszChaos.ProofsB
