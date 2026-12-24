module
public import ChaosF.Section4.Proofs.TubeGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def tubeIntercept (N : ℕ) (g : TubeIndex) : Pos := tubeGridPos (tubeMesh N) g.1.1
noncomputable def tubeVelocity (N : ℕ) (g : TubeIndex) : Pos := tubeGridPos (tubeMesh N) g.1.2
noncomputable def tubeStart (N : ℕ) (g : TubeIndex) : ℝ := tubeMesh N*(g.2:ℝ)-tubeMesh N
noncomputable def tubeLength (N : ℕ) (h : ℝ) (g : TubeIndex) : ℝ :=
  100*h*logScale N^2/(logScale N^2+‖tubeVelocity N g‖)

def tubeEvent (N : ℕ) (h r : ℝ) (g : TubeIndex) : Set Phase :=
  {z | ‖z.2‖ ≤ logScale N^2 ∧ ∃ u∈Icc (tubeStart N g) (tubeStart N g+tubeLength N h g),
    ‖(tubeIntercept N g+u•tubeVelocity N g)-(z.1+u•z.2)‖ ≤ 21*r}

set_option maxHeartbeats 600000 in
theorem tube_event_meas (N : ℕ) (h r : ℝ) (g : TubeIndex) : MeasurableSet (tubeEvent N h r g) := by
  unfold tubeEvent
  change MeasurableSet ({z : Phase | ‖z.2‖ ≤ logScale N^2} ∩ {z : Phase | ∃ u∈Icc (tubeStart N g) (tubeStart N g+tubeLength N h g), ‖(tubeIntercept N g+u•tubeVelocity N g)-(z.1+u•z.2)‖ ≤ 21*r})
  refine (measurableSet_le (measurable_snd.norm : Measurable (fun z : Phase => ‖z.2‖)) measurable_const).inter ?_
  let F : Phase → Phase × Phase := fun z => ((tubeIntercept N g,tubeVelocity N g),z)
  have hF : Measurable F := measurable_const.prodMk measurable_id
  have HM := (free_hit_meas (21*r) (tubeStart N g) (tubeStart N g+tubeLength N h g)).preimage hF
  exact HM

theorem tube_event_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {t : ℝ} (ht : t∈paddedWindow T pad)
    (N : ℕ) (hN : 2 ≤ N) (h r : ℝ) (hr : 0 < r) (hrh : r ≤ h)
    (g : TubeIndex) :
    (RepulsiveChaos.markLaw f t) (tubeEvent N h r g) ≤ ENNReal.ofReal (1000000*coarseMassK C c*h*logScale N^2*r^2) := by
  let U := logScale N^2
  let v := tubeVelocity N g
  let lo := tubeStart N g
  let W := U+‖v‖
  let l := tubeLength N h g
  let x := tubeIntercept N g+lo•v
  have hL : 1 ≤ logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hU : 1 ≤ U := one_le_pow₀ hL
  have hW : 0 < W := by unfold W; linarith [norm_nonneg v]
  have hh : 0 < h := hr.trans_le hrh
  have hl : 0 < l := by unfold l tubeLength; change 0 < 100*h*U/W; positivity
  have hsub : tubeEvent N h r g ⊆ {z | ‖v-z.2‖ ≤ W ∧ ∃ u∈Icc lo (lo+l),
      ‖(x+(u-lo)•v)-(z.1+u•z.2)‖ ≤ 21*r} := by
    rintro z ⟨hz,u,hu,hx⟩
    refine ⟨(norm_sub_le _ _).trans (by unfold W; linarith),u,hu,?_⟩
    have he : x+(u-lo)•v=tubeIntercept N g+u•tubeVelocity N g := by unfold x v; rw [sub_smul]; abel
    rwa [he]
  refine (measure_mono hsub).trans ((free_visit_bound hf ht x v lo l (21*r) W hl (by positivity) hW).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hM := coarseMassK_nonneg C c hf.C_pos.le
  have hlW : l*W=100*h*U := by
    unfold l tubeLength
    change 100*h*U/W*W=_
    exact div_mul_cancel₀ _ hW.ne'
  have h1 : r^3 ≤ h*U*r^2 := by
    calc
      _ = r*r^2 := by ring
      _ ≤ h*r^2 := mul_le_mul_of_nonneg_right hrh (by positivity)
      _ ≤ h*U*r^2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : l*(21*r)^2*W=44100*h*U*r^2 := by
    calc _ = (l*W)*(21*r)^2 := by ring
      _ = _ := by rw [hlW]; ring
  rw [h2]
  change 16*coarseMassK C c*((21*r)^3+44100*h*U*r^2) ≤ _
  have h3 : (21*r)^3 ≤ 9261*h*U*r^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hM,mul_nonneg hM (show 0 ≤ h*U*r^2 by positivity)]

/-- Mesh estimates, with ample scale separation from the smallest tube. -/
theorem tube_mesh_bounds (N : ℕ) (hN : 2 ≤ N) (h r : ℝ) (hr : (N:ℝ)^(-1:ℝ) ≤ r) (hrh : r ≤ h) :
    12*tubeMesh N ≤ r ∧ tubeMesh N*(N:ℝ)^3 ≤ h ∧ tubeMesh N ≤ h ∧ tubeMesh N ≤ 1 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  have h5 : 12 ≤ (N:ℝ)^5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 5
    norm_num at h
    linarith
  have h2 : 1 ≤ (N:ℝ)^2 := one_le_pow₀ (by linarith)
  have h6 : 1 ≤ (N:ℝ)^6 := one_le_pow₀ (by linarith)
  have hmin : 12*tubeMesh N ≤ (N:ℝ)^(-1:ℝ) := by
    unfold tubeMesh
    rw [Real.rpow_neg_one]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h5 hn0.le]
  have h3 : tubeMesh N*(N:ℝ)^3 ≤ (N:ℝ)^(-1:ℝ) := by
    unfold tubeMesh
    rw [Real.rpow_neg_one]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (N:ℝ)^4 by positivity)]
  exact ⟨hmin.trans hr,h3.trans (hr.trans hrh),(by linarith [tube_mesh_pos N hN,hmin,hr,hrh]),
    (by unfold tubeMesh; exact (div_le_one (by positivity)).2 h6)⟩

set_option maxHeartbeats 600000 in
/-- Any original slow-flight tube is contained in a grid event. Only
intercept, velocity and start time are rounded; the length of the
grid tube is determined by the grid velocity. -/
theorem tube_grid_covers (N : ℕ) (hN : 2 ≤ N) (h r : ℝ) (hr : (N:ℝ)^(-1:ℝ) ≤ r)
    (hrh : r ≤ h) (hh : h ≤ 1) (x v : Pos) (hx : ‖x‖ ≤ 2*(N:ℝ)^3) (hv : ‖v‖ ≤ 2*(N:ℝ)^3)
    (u₀ : ℝ) (hu₀ : u₀∈Icc (-1:ℝ) 1) (l : ℝ) (hl : l∈Icc 0 (10*h*logScale N^2/(logScale N^2+‖v‖))) :
    ∃ g∈tubeGrid N, {z : Phase | ‖z.2‖ ≤ logScale N^2 ∧ ∃ u∈Icc u₀ (u₀+l),
      ‖(x+(u-u₀)•v)-(z.1+u•z.2)‖ ≤ 20*r} ⊆ tubeEvent N h r g := by
  let δ := tubeMesh N
  let U := logScale N^2
  have hδ := tube_mesh_pos N hN
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hU : 1 ≤ U := one_le_pow₀ hL
  have hhpos : 0 < h := (Real.rpow_pos_of_pos (by linarith : 0 < (N:ℝ)) _).trans_le (hr.trans hrh)
  obtain ⟨hδr,hδN,hδh,hδ1⟩ := tube_mesh_bounds N hN h r hr hrh
  have huabs : |u₀| ≤ 1 := abs_le.mpr hu₀
  let p := x-u₀•v
  have hp : ‖p‖ ≤ 4*(N:ℝ)^3 := by
    unfold p
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have h := mul_le_of_le_one_left (norm_nonneg v) huabs
    linarith
  obtain ⟨i,hi,hierr⟩ := tube_round_vec N hN p hp
  obtain ⟨j,hj,hjerr⟩ := tube_round_vec N hN v (hv.trans (by nlinarith [show 0≤(N:ℝ)^3 by positivity]))
  let k := ⌊u₀/δ+1/2⌋
  have hk := tube_round_coord N hN u₀ (huabs.trans (by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 3
    norm_num at hh
    linarith))
  let g : TubeIndex := ((i,j),k)
  have hg : g∈tubeGrid N := by unfold tubeGrid g; exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hk⟩
  let w := tubeVelocity N g
  let lo := tubeStart N g
  let W := U+‖w‖
  let W₀ := U+‖v‖
  let L := tubeLength N h g
  have hW : 0 < W := by unfold W; linarith [norm_nonneg w]
  have hW₀ : 0 < W₀ := by unfold W₀; linarith [norm_nonneg v]
  have hw : ‖v-w‖ ≤ δ := hjerr
  have hwp : ‖w‖ ≤ ‖v‖+δ := by
    have h := norm_sub_norm_le w v
    rw [norm_sub_rev] at h
    linarith
  have hWle : W ≤ 2*W₀ := by unfold W W₀; linarith [norm_nonneg v]
  have hLw : L*W=100*h*U := by
    unfold L tubeLength
    change 100*h*U/W*W=_
    exact div_mul_cancel₀ _ hW.ne'
  have htime : |u₀-δ*(k:ℝ)| ≤ δ/2 := by
    have ht := tube_floor_round_abs (u₀/δ)
    have he : u₀-δ*(k:ℝ)=δ*(u₀/δ-(k:ℝ)) := by have hm : δ≠0 := hδ.ne'; field_simp [hm]
    rw [he,abs_mul,abs_of_nonneg hδ.le]
    exact (mul_le_mul_of_nonneg_left ht hδ.le).trans_eq (by ring)
  have hlo : lo ≤ u₀ ∧ u₀ ≤ lo+2*δ := by
    change δ*(k:ℝ)-δ ≤ u₀ ∧ u₀ ≤ δ*(k:ℝ)-δ+2*δ
    exact ⟨by linarith [(abs_le.mp htime).1], by linarith [(abs_le.mp htime).2]⟩
  have hlW₀ : l*W₀ ≤ 10*h*U := (le_div_iff₀ hW₀).mp hl.2
  have hlW : l*W ≤ 20*h*U := by
    have h := mul_le_mul_of_nonneg_left hWle hl.1
    nlinarith
  have hδW : δ*W ≤ 4*h*U := by
    have h1 := mul_le_mul_of_nonneg_left (hwp.trans (add_le_add hv (le_refl δ))) hδ.le
    have h2 : δ*U ≤ h*U := mul_le_mul_of_nonneg_right hδh (by positivity)
    have h3 : δ*δ ≤ h := (mul_le_of_le_one_right hδ.le hδ1).trans hδh
    unfold W
    nlinarith [mul_nonneg hhpos.le (show 0 ≤ U-1 by linarith)]
  have hend : u₀+l ≤ lo+L := by
    have h : (l+2*δ)*W ≤ L*W := by nlinarith [hLw,hlW,hδW,mul_nonneg hhpos.le (show 0 ≤ U by linarith)]
    have hh' := (mul_le_mul_iff_left₀ hW).mp h
    linarith [hlo.2]
  have hl10 : l ≤ 10 := by
    have h1 : U ≤ W₀ := le_add_of_nonneg_right (norm_nonneg v)
    have h2 : 10*h*U ≤ 10*W₀ := by nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ U by linarith)]
    exact (mul_le_mul_iff_left₀ hW₀).mp (hlW₀.trans h2)
  refine ⟨g,hg,?_⟩
  rintro z ⟨hz,u,hu,hxu⟩
  have hu11 : |u| ≤ 11 := by exact abs_le.mpr ⟨by linarith [hu.1,hu₀.1],by linarith [hu.2,hu₀.2]⟩
  refine ⟨hz,u,⟨hlo.1.trans hu.1,hu.2.trans hend⟩,?_⟩
  have hP : ‖p-tubeIntercept N g‖ ≤ δ := hierr
  have he : tubeIntercept N g+u•w-(z.1+u•z.2) =
      (x+(u-u₀)•v-(z.1+u•z.2))-((p-tubeIntercept N g)+u•(v-w)) := by
    unfold p
    rw [sub_smul,smul_sub]
    abel
  change ‖tubeIntercept N g+u•w-(z.1+u•z.2)‖ ≤ _
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hdist := norm_add_le (p-tubeIntercept N g) (u•(v-w))
  rw [norm_smul,Real.norm_eq_abs] at hdist
  have hm := mul_le_mul hu11 hw (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 11)
  linarith
end ChaosF.Proofs
