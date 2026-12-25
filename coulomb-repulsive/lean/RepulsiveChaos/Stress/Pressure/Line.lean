module
public import RepulsiveChaos.Stress.Pressure.Plane
public import RepulsiveChaos.Stress.Pressure.GridJoint

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

def pressureAxis (k : Fin 3) : CoordinateProj 1 := ⟨fun _ => k,fun _ _ _ => Subsingleton.elim _ _⟩

theorem pressure_line_cube_identity {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) (k : Fin 3) :
    (cubeMatrix p a (pressureAxis k) H τ b m).det =
      cubeVel a H τ m k k + (m.card:ℝ)*cubeForce p a H τ m k k := by
  by_cases hm : m.Nonempty
  · rw [(pressure_cube_det_of_input (@cube_det_identity_proof) p a (pressureAxis k) H τ b m).1 hm,
      Matrix.det_fin_one]
    unfold projectMatrix
    change (m.card:ℝ)*((m.card:ℝ)⁻¹ * cubeVel a H τ m k k+cubeForce p a H τ m k k) = _
    have hm0 : (m.card:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hm))
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hm]
    simp [cubeMatrix,cubeVel,cubeForce]

theorem pressure_line_cube_lower_vel {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) (k : Fin 3) :
    (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), (scaledW a H τ i j k)^2) ≤
      (cubeMatrix p a (pressureAxis k) H τ b m).det := by
  rw [pressure_line_cube_identity]
  have hF : 0 ≤ cubeForce p a H τ m k k := by
    unfold cubeForce
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,outerMatrix]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (pressure_scaledStress_nonneg p a hp H τ i j) (mul_self_nonneg _)
  have he : (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), (scaledW a H τ i j k)^2) =
      cubeVel a H τ m k k := by
    simp [cubeVel,Matrix.sum_apply,outerMatrix,pow_two]
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hF)

theorem pressure_line_cube_lower_force {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    (m.card:ℝ)* (∑ k : Fin 3, cubeForce p a H τ m k k) ≤
      ∑ k : Fin 3, (cubeMatrix p a (pressureAxis k) H τ b m).det := by
  simp_rw [pressure_line_cube_identity,Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  apply le_add_of_nonneg_left
  unfold cubeVel
  simp only [Matrix.sum_apply,outerMatrix]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

noncomputable def pressureRound (v : Pos) : Frame := fun k => ⌊v k⌋

theorem pressureRound_dist (v : Pos) : ‖v-frameVec (pressureRound v)‖ ≤ 2 := by
  have h k : 0 ≤ (v-frameVec (pressureRound v)) k ∧ (v-frameVec (pressureRound v)) k < 1 := by
    change 0 ≤ v k-(⌊v k⌋:ℝ) ∧ v k-(⌊v k⌋:ℝ)<1
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (v k)]⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  have h' k : ‖(v-frameVec (pressureRound v)) k‖^2 ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (h k).1]
    nlinarith [(h k).1,(h k).2]
  nlinarith [h' 0,h' 1,h' 2]

theorem pressureRound_neighbor {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n)
    (hj : ‖scaledW a H τ i j‖ ≤ 1) :
    ‖scaledV a H τ j-frameVec (pressureRound (scaledV a H τ i))‖ ≤ 5 := by
  have h := norm_sub_le (scaledV a H τ i-frameVec (pressureRound (scaledV a H τ i)))
    (scaledW a H τ i j)
  have he : scaledV a H τ i-frameVec (pressureRound (scaledV a H τ i))-scaledW a H τ i j =
      scaledV a H τ j-frameVec (pressureRound (scaledV a H τ i)) := by unfold scaledW; abel
  rw [he] at h
  linarith [pressureRound_dist (scaledV a H τ i)]

theorem pressureRound_pair_labels {n : ℕ} (a : StressPaths n) (H τ R : ℝ) (i j : Fin n)
    (offset : Pos) (hW : ‖scaledW a H τ i j‖ ≤ 1)
    (hQ : cubeIndex R offset (a.x (τ/H) i) = cubeIndex R offset (a.x (τ/H) j)) :
    let b := pressureRound (scaledV a H τ i)
    let Q := cubeIndex R offset (a.x (τ/H) i)
    i ∈ cubeLabels a H τ R offset b Q ∧ j ∈ cubeLabels a H τ R offset b Q := by
  dsimp only
  constructor
  · simp only [cubeLabels,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (pressureRound_dist _).trans (by norm_num)
  · simp only [cubeLabels,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hQ.symm,pressureRound_neighbor a H τ i j hW⟩

theorem pressure_select_sum {ι κ : Type*} [Fintype ι] (w : ι → ℝ≥0∞)
    (F : κ → ι → ℝ≥0∞) (hF : ∀ i, ∃ k, w i ≤ F k i) :
    (∑ i, w i) ≤ ∑' k, ∑ i, F k i := by
  have hw : (∑ i, w i) = ∑' i, w i := (tsum_fintype w).symm
  rw [hw]
  have he : (∑' k, ∑ i, F k i) = ∑' k, ∑' i, F k i := by
    congr 1
    funext k
    exact (tsum_fintype (F k)).symm
  rw [he]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro i
  obtain ⟨k,hk⟩ := hF i
  exact hk.trans (ENNReal.le_tsum (f:=fun k => F k i) k)

theorem pressure_line_weighted_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (H τ R : ℝ) (offset : Pos) (k : Fin 3)
    (w : Fin n → Fin n → ℝ) (hw0 : ∀ i j, 0 ≤ w i j)
    (hw : ∀ i j, w i j ≤ (scaledW a H τ i j k)^2)
    (hW : ∀ i j, 0 < w i j → ‖scaledW a H τ i j‖ ≤ 1) :
    (∑ i, ∑ j ∈ Finset.Ioi i,
      ENNReal.ofReal (if cubeIndex R offset (a.x (τ/H) i)=cubeIndex R offset (a.x (τ/H) j)
        then w i j else 0)) ≤
    ∑' b : Frame, ∑' Q : Frame, ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b
      (cubeLabels a H τ R offset b Q)).det) := by
  let F (bQ : Frame × Frame) (ij : Fin n × Fin n) :=
    if ij.1 < ij.2 ∧ ij.1 ∈ cubeLabels a H τ R offset bQ.1 bQ.2 ∧
      ij.2 ∈ cubeLabels a H τ R offset bQ.1 bQ.2 then ENNReal.ofReal (w ij.1 ij.2) else 0
  let W (ij : Fin n × Fin n) :=
    if ij.1 < ij.2 ∧ cubeIndex R offset (a.x (τ/H) ij.1)=cubeIndex R offset (a.x (τ/H) ij.2)
      then ENNReal.ofReal (w ij.1 ij.2) else 0
  have hsel (ij : Fin n × Fin n) : ∃ bQ, W ij ≤ F bQ ij := by
    by_cases h : ij.1 < ij.2 ∧ cubeIndex R offset (a.x (τ/H) ij.1)=cubeIndex R offset (a.x (τ/H) ij.2)
    · by_cases hpos : 0 < w ij.1 ij.2
      · let b := pressureRound (scaledV a H τ ij.1)
        let Q := cubeIndex R offset (a.x (τ/H) ij.1)
        obtain ⟨hi,hj⟩ := pressureRound_pair_labels a H τ R ij.1 ij.2 offset (hW _ _ hpos) h.2
        refine ⟨(b,Q),?_⟩
        dsimp [W,F]
        rw [if_pos h,if_pos ⟨h.1,hi,hj⟩]
      · exact ⟨(0,0),by simp [W,h,ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hpos)]⟩
    · exact ⟨(0,0),by simp [W,h]⟩
  have hs := pressure_select_sum W F hsel
  have hWsum : (∑ ij, W ij) = ∑ i, ∑ j ∈ Finset.Ioi i,
      ENNReal.ofReal (if cubeIndex R offset (a.x (τ/H) i)=cubeIndex R offset (a.x (τ/H) j)
        then w i j else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [show Finset.Ioi i = Finset.univ.filter (fun j => i < j) from by ext j; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> by_cases hQ : cubeIndex R offset (a.x (τ/H) i)=cubeIndex R offset (a.x (τ/H) j) <;>
      simp [W,hij,hQ]
  rw [hWsum] at hs
  refine hs.trans ?_
  rw [ENNReal.tsum_prod (f:=fun b Q => ∑ i, F (b,Q) i)]
  apply ENNReal.tsum_le_tsum
  intro b
  apply ENNReal.tsum_le_tsum
  intro Q
  let m := cubeLabels a H τ R offset b Q
  have he : (∑ ij : Fin n × Fin n, F (b,Q) ij) =
      ∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), ENNReal.ofReal (w i j) := by
    rw [Fintype.sum_prod_type,pressure_sum_mem m]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ m
    · rw [if_pos hi,Finset.sum_filter,pressure_sum_mem m]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ m <;> by_cases hij : i < j <;> simp [F,m,hi,hj,hij] at *
    · simp [F,m,hi]
  rw [he]
  have he' : ∀ i : Fin n, (∑ j ∈ m.filter (fun j => i < j), ENNReal.ofReal (w i j)) =
      ENNReal.ofReal (∑ j ∈ m.filter (fun j => i < j), w i j) :=
    fun i => (ENNReal.ofReal_sum_of_nonneg (fun j _ => hw0 i j)).symm
  -- combine nonnegative finite real sums.
  have hh : (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), ENNReal.ofReal (w i j)) =
      ENNReal.ofReal (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), w i j) := by
    simp_rw [he']
    exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hw0 i j)).symm
  rw [hh]
  exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hw i j).trans
    (pressure_line_cube_lower_vel p a hp H τ b m k))

def pressureGridBox (R : ℝ) : Set Pos := {y | ∀ k, 0 ≤ y k ∧ y k < R}

theorem pressureGridBox_meas (R : ℝ) : MeasurableSet (pressureGridBox R) := by
  have he : pressureGridBox R = WithLp.ofLp ⁻¹' (univ.pi (fun _ : Fin 3 => Ico 0 R)) := by
    ext y
    simp [pressureGridBox]
  rw [he]
  exact (MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ico)).preimage
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable

theorem pressureGridBox_volume (R : ℝ) (hR : 0 < R) :
    volume (pressureGridBox R) = ENNReal.ofReal (R^3) := by
  have he : pressureGridBox R = WithLp.ofLp ⁻¹' (univ.pi (fun _ : Fin 3 => Ico 0 R)) := by
    ext y
    simp [pressureGridBox]
  rw [he,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    ((MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ico)).nullMeasurableSet),
    volume_pi,Measure.pi_pi]
  simp only [Real.volume_Ico,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hR.le]


theorem pressure_cubeIndex_offset_meas (R : ℝ) (x : Pos) (Q : Frame) :
    MeasurableSet {y : Pos | cubeIndex R y x=Q} := by
  have he : {y : Pos | cubeIndex R y x=Q} =
      ⋂ k : Fin 3, (fun y : Pos => (x k-y k)/R) ⁻¹' Ico (Q k:ℝ) (Q k+1) := by
    ext y
    simp [cubeIndex,funext_iff,Int.floor_eq_iff]
  rw [he]
  exact MeasurableSet.iInter fun k =>
    measurableSet_Ico.preimage (((continuous_const (y:=x k)).sub (PiLp.continuous_apply _ _ k)).div_const R).measurable

theorem pressure_sameCube_meas (R : ℝ) (x z : Pos) :
    MeasurableSet {y : Pos | cubeIndex R y x=cubeIndex R y z} := by
  have he : {y : Pos | cubeIndex R y x=cubeIndex R y z} =
      ⋃ Q : Frame, {y : Pos | cubeIndex R y x=Q} ∩ {y : Pos | cubeIndex R y z=Q} := by
    ext y
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    constructor
    · intro h
      exact ⟨cubeIndex R y z,h,rfl⟩
    · rintro ⟨Q,hx,hz⟩
      exact hx.trans hz.symm
  rw [he]
  exact MeasurableSet.iUnion fun Q => (pressure_cubeIndex_offset_meas R x Q).inter
    (pressure_cubeIndex_offset_meas R z Q)

theorem pressure_sameCube_mass (R : ℝ) (hR : 0 < R) (x z : Pos) (hxz : ‖x-z‖ ≤ R/4) :
    ENNReal.ofReal (R^3/4) ≤ volume (pressureGridBox R ∩ {y | cubeIndex R y x=cubeIndex R y z}) := by
  let X : Fin 2 → Pos := ![x,z]
  have hdiam (i j : Fin 2) : ‖X i-X j‖ ≤ R/4 := by
    fin_cases i <;> fin_cases j <;> simp [X, norm_sub_rev] <;> (first | exact hxz | linarith)
  have h := grid_translation_mass_proof R hR 2 (by norm_num) X hdiam
  apply h.trans (measure_mono ?_)
  intro y hy
  exact ⟨hy.1,by simpa [X] using hy.2 0 1⟩

theorem pressure_grid_pair_integral (R : ℝ) (hR : 0 < R) (x z : Pos) (w : ℝ)
    (hw0 : 0 ≤ w) (hw : 0 < w → ‖x-z‖ ≤ R/4) :
    ENNReal.ofReal (R^3/4)*ENNReal.ofReal w ≤
      ∫⁻ y in pressureGridBox R, ENNReal.ofReal (if cubeIndex R y x=cubeIndex R y z then w else 0) := by
  by_cases h : 0 < w
  · have he : (fun y : Pos => ENNReal.ofReal (if cubeIndex R y x=cubeIndex R y z then w else 0)) =
        {y : Pos | cubeIndex R y x=cubeIndex R y z}.indicator (fun _ => ENNReal.ofReal w) := by
      funext y
      by_cases hy : cubeIndex R y x=cubeIndex R y z <;> simp [hy]
    rw [he,lintegral_indicator (pressure_sameCube_meas R x z),lintegral_const,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Measure.restrict_apply (pressure_sameCube_meas R x z),inter_comm,mul_comm]
    exact mul_le_mul_right (pressure_sameCube_mass R hR x z (hw h)) _
  · have hwz : w=0 := le_antisymm (le_of_not_gt h) hw0
    simp [hwz]

theorem pressure_line_grid_slice {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (H τ R : ℝ) (hR : 0 < R) (k : Fin 3)
    (w : Fin n → Fin n → ℝ) (hw0 : ∀ i j, 0 ≤ w i j)
    (hw : ∀ i j, w i j ≤ (scaledW a H τ i j k)^2)
    (hW : ∀ i j, 0 < w i j → ‖scaledW a H τ i j‖ ≤ 1)
    (hR' : ∀ i j, 0 < w i j → scaledR a H τ i j ≤ R/4) :
    ENNReal.ofReal (R^3/4) * (∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (w i j)) ≤
      ∫⁻ offset in pressureGridBox R, ∑' b : Frame, ∑' Q : Frame,
        ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ R offset b Q)).det) := by
  have hm (i j : Fin n) : Measurable (fun y : Pos =>
      ENNReal.ofReal (if cubeIndex R y (a.x (τ/H) i)=cubeIndex R y (a.x (τ/H) j)
        then w i j else 0)) :=
    (measurable_const.ite (pressure_sameCube_meas R _ _) measurable_const).ennreal_ofReal
  have h := lintegral_mono (μ:=volume.restrict (pressureGridBox R))
    (fun offset => pressure_line_weighted_pointwise p a hp H τ R offset k w hw0 hw hW)
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hm i j)] at h
  simp_rw [lintegral_finsetSum _ (fun j _ => hm _ j)] at h
  apply le_trans _ h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact pressure_grid_pair_integral R hR _ _ (w i j) (hw0 i j) (hR' i j)

theorem pressure_line_grid_time {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s R : ℝ) (hR : 0 < R) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (k : Fin 3) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ offset : Pos, (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ R offset b Q)).det)) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^2))
    (w : ℝ → Fin n → Fin n → ℝ)
    (hw0 : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 ≤ w τ i j)
    (hw : ∀ τ ∈ Icc 0 (H*s), ∀ i j, w τ i j ≤ (scaledW a H τ i j k)^2)
    (hW : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 < w τ i j → ‖scaledW a H τ i j‖ ≤ 1)
    (hR' : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 < w τ i j → scaledR a H τ i j ≤ R/4) :
    (∫⁻ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (w τ i j)) ≤
      ENNReal.ofReal (4*C*R*(stressJReal p a s)^2) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 (H*s))
  let ν : Measure Pos := volume.restrict (pressureGridBox R)
  let F (q : ℝ × Pos) := ∑' b : Frame, ∑' Q : Frame, ENNReal.ofReal
    ((cubeMatrix p a (pressureAxis k) H q.1 b (cubeLabels a H q.1 R q.2 b Q)).det)
  have hmeas : AEMeasurable F (μ.prod ν) := by
    apply AEMeasurable.tsum
    intro b
    apply AEMeasurable.tsum
    intro Q
    have h := pressure_cube_det_product_aemeasurable p a ha (pressureAxis k) H s R hH hs b Q ν
    simpa [F,μ] using h
  have hswap : (∫⁻ τ, ∫⁻ offset, F (τ,offset) ∂ν ∂μ) =
      ∫⁻ offset, ∫⁻ τ, F (τ,offset) ∂μ ∂ν :=
    (lintegral_prod F hmeas).symm.trans (lintegral_prod_symm F hmeas)
  have hpos : 0 < R^3/4 := by positivity
  have hlow : ENNReal.ofReal (R^3/4) *
      (∫⁻ τ, ∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (w τ i j) ∂μ) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^2) * ENNReal.ofReal (R^3) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ τ, ∫⁻ offset, F (τ,offset) ∂ν ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ hτ
        exact pressure_line_grid_slice p a ha.valid H τ R hR k _ (hw0 τ hτ) (hw τ hτ) (hW τ hτ) (hR' τ hτ)
      _ = _ := hswap
      _ ≤ ∫⁻ _offset, ENNReal.ofReal (C*R*(stressJReal p a s)^2) ∂ν :=
        lintegral_mono hCube
      _ = _ := by
        rw [lintegral_const]
        unfold ν
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,pressureGridBox_volume R hR]
  have hdiv : (∫⁻ τ, ∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (w τ i j) ∂μ) ≤
      (ENNReal.ofReal (C*R*(stressJReal p a s)^2)*ENNReal.ofReal (R^3))/ENNReal.ofReal (R^3/4) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hpos] at hdiv
  convert hdiv using 2
  field_simp

noncomputable def pressureAxisWeight {n : ℕ} (a : StressPaths n) (H u τ : ℝ)
    (k : Fin 3) (i j : Fin n) : ℝ :=
    if scaledR a H τ i j ≤ u ∧ ‖scaledW a H τ i j‖ ≤ 1 then (scaledW a H τ i j k)^2 else 0

theorem pressureAxisWeight_nonneg {n : ℕ} (a : StressPaths n) (H u τ : ℝ)
    (k : Fin 3) (i j : Fin n) : 0 ≤ pressureAxisWeight a H u τ k i j := by
  unfold pressureAxisWeight
  split <;> positivity

theorem pressureAxisWeight_aemeasurable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s u : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (k : Fin 3) (i j : Fin n) :
    AEMeasurable (fun τ => pressureAxisWeight a H u τ k i j) (volume.restrict (Icc 0 (H*s))) := by
  have hHs : 0 ≤ H*s := mul_nonneg (by linarith [hH.choose_spec.2.1]) hs.1
  have hr := (pressure_scaledR_cont p a ha H s hH hs i j).comp_continuous
    (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hv (i : Fin n) := (pressure_scaledV_cont p a ha H s hH hs i).comp_continuous
    (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hW : Continuous (fun τ => scaledW a H (pressureClamp H s τ) i j) := (hv i).sub (hv j)
  have hm : Measurable (fun τ => pressureAxisWeight a H u (pressureClamp H s τ) k i j) := by
    unfold pressureAxisWeight
    exact ((((PiLp.continuous_apply _ _ k).comp hW).pow 2).measurable).ite
      ((measurableSet_le hr.measurable measurable_const).inter
        (measurableSet_le hW.norm.measurable measurable_const)) measurable_const
  apply hm.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ hτ
  rw [pressureClamp_eq hτ]

theorem pressure_scaled_close_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s u : ℝ) (hu : 0 < u) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos,
      (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ (4*u) offset b Q)).det)) ≤
      ENNReal.ofReal (C*(4*u)*(stressJReal p a s)^2)) :
    (∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i,
      if scaledR a H τ i j ≤ u ∧ ‖scaledW a H τ i j‖ ≤ 1 then ‖scaledW a H τ i j‖^2 else 0) ≤
        48*C*u*(stressJReal p a s)^2 := by
  let f (τ : ℝ) := ∑ i, ∑ j ∈ Finset.Ioi i,
      if scaledR a H τ i j ≤ u ∧ ‖scaledW a H τ i j‖ ≤ 1 then ‖scaledW a H τ i j‖^2 else 0
  let g (k : Fin 3) (τ : ℝ) := ∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (pressureAxisWeight a H u τ k i j)
  have hg (k : Fin 3) : AEMeasurable (g k) (volume.restrict (Icc 0 (H*s))) := by
    unfold g
    apply Finset.aemeasurable_fun_sum
    intro i _
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (pressureAxisWeight_aemeasurable p a ha H s u hH hs k i j).ennreal_ofReal
  have he (τ : ℝ) : ENNReal.ofReal (f τ) = ∑ k : Fin 3, g k τ := by
    unfold f g
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by split <;> positivity)]
    have hinner (i : Fin n) :
      ENNReal.ofReal (∑ j ∈ Finset.Ioi i, if scaledR a H τ i j ≤ u ∧ ‖scaledW a H τ i j‖ ≤ 1 then ‖scaledW a H τ i j‖^2 else 0) =
        ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (if scaledR a H τ i j ≤ u ∧ ‖scaledW a H τ i j‖ ≤ 1 then ‖scaledW a H τ i j‖^2 else 0) :=
      ENNReal.ofReal_sum_of_nonneg (fun j _ => by split <;> positivity)
    simp_rw [hinner]
    -- put the coordinate sum inside the pair sums (or use Ioi filter on the inner sum).
    have hpair (i j : Fin n) :
        ENNReal.ofReal (if scaledR a H τ i j ≤ u ∧ ‖scaledW a H τ i j‖ ≤ 1 then ‖scaledW a H τ i j‖^2 else 0) =
        ∑ k : Fin 3, ENNReal.ofReal (pressureAxisWeight a H u τ k i j) := by
      unfold pressureAxisWeight
      split
      · rename_i h
        simp only [h,if_true]
        rw [EuclideanSpace.norm_sq_eq,ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
        simp [Real.norm_eq_abs,sq_abs]
      · rename_i h
        simp [h]
    simp_rw [hpair]
    have hswap (i : Fin n) :
      (∑ j ∈ Finset.Ioi i, ∑ k : Fin 3, ENNReal.ofReal (pressureAxisWeight a H u τ k i j)) =
        ∑ k : Fin 3, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (pressureAxisWeight a H u τ k i j) := Finset.sum_comm
    simp_rw [hswap]
    exact Finset.sum_comm
  have hbound (k : Fin 3) : (∫⁻ τ in Icc 0 (H*s), g k τ) ≤
      ENNReal.ofReal (16*C*u*(stressJReal p a s)^2) := by
    have h := pressure_line_grid_time p a ha H s (4*u) (by positivity) hH hs k C hC (hCube k)
      (fun τ i j => pressureAxisWeight a H u τ k i j)
      (fun τ _ i j => pressureAxisWeight_nonneg a H u τ k i j)
      (fun τ _ i j => by unfold pressureAxisWeight; split; exact le_rfl; positivity)
      (fun τ _ i j h => by unfold pressureAxisWeight at h; split at h; rename_i h' ; exact h'.2; linarith)
      (fun τ _ i j h => by unfold pressureAxisWeight at h; split at h; rename_i h'; linarith [h'.1]; linarith)
    convert h using 2 <;> ring
  have hn (τ : ℝ) : 0 ≤ f τ := by
    unfold f
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> positivity
  change (∫ τ in Icc 0 (H*s), f τ) ≤ _
  by_cases hi : IntegrableOn f (Icc 0 (H*s))
  · have hh : ENNReal.ofReal (∫ τ in Icc 0 (H*s), f τ) ≤
        ENNReal.ofReal (48*C*u*(stressJReal p a s)^2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
      simp_rw [he]
      rw [lintegral_finsetSum' _ (fun k _ => hg k)]
      apply (Finset.sum_le_sum fun k _ => hbound k).trans
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      ring_nf
      exact le_rfl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  · rw [integral_undef hi]
    positivity

end RepulsiveChaos
