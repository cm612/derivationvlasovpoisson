module
public import RepulsiveChaos.Stress.Pressure.Cube
public import RepulsiveChaos.Stress.Pressure.Action
public import RepulsiveChaos.Stress.Pressure.Meas
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric
open scoped ENNReal Classical

theorem pressure_PSD_det_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : PSD M) : 0 ≤ M.det :=
  (finiteDim_posSemidef hM).det_nonneg

theorem pressure_det_mono {d : ℕ} (hd : 1 ≤ d)
    (M A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (hA : PSD A) (hMA : PSD (M-A)) :
    A.det^(1/(d:ℝ)) ≤ M.det^(1/(d:ℝ)) := by
  have h := determinant_superadditive hd A (M-A) hA hMA
  rw [add_sub_cancel] at h
  exact (le_add_of_nonneg_right (Real.rpow_nonneg (pressure_PSD_det_nonneg hMA) _)).trans h

theorem pressure_det_sum_le {d : ℕ} (hd : 1 ≤ d) {ι : Type*}
    (T : Finset ι) (A : ι → Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (hA : ∀ i ∈ T, PSD (A i)) :
    (∑ i ∈ T, (A i).det^(1/(d:ℝ))) ≤ (∑ i ∈ T, A i).det^(1/(d:ℝ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp; positivity
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hA' : ∀ j ∈ T, PSD (A j) := fun j hj => hA j (Finset.mem_insert_of_mem hj)
    exact (add_le_add_right (ih hA') _).trans
      (determinant_superadditive hd _ _ (hA i (Finset.mem_insert_self _ _)) (pressure_PSD_sum T A hA'))

theorem pressure_det_smul {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (hA : PSD A) (c : ℝ) (hc : 0 ≤ c) :
    (c • A).det^(1/(d:ℝ)) = c^(1+1/(d:ℝ))*A.det^(1/(d:ℝ)) := by
  rw [Matrix.det_smul,Fintype.card_fin,Real.mul_rpow (pow_nonneg hc _) (pressure_PSD_det_nonneg hA),
    ← Real.rpow_natCast, ← Real.rpow_mul hc]
  congr 2
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hd)
  push_cast
  field_simp

theorem pressure_cubeMatrix_PSD {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    PSD (cubeMatrix p a P H τ b m) := by
  unfold cubeMatrix
  apply pressure_PSD_add
  · apply pressure_PSD_sum
    intro i _
    exact pressure_PSD_outer _
  · apply pressure_PSD_sum
    intro i _
    apply pressure_PSD_sum
    intro j _
    exact pressure_PSD_smul (pressure_PSD_outer _) (pressure_scaledStress_nonneg p a hp H τ i j)

noncomputable def pressureBallMass (d : ℕ) : ℝ :=
    (volume (ball (0 : Space d) 1)).toReal

omit [RepulsiveChaos.ProfileFamily] in
theorem pressureBallMass_pos (d : ℕ) : 0 < pressureBallMass d :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one)) measure_ball_lt_top.ne

omit [RepulsiveChaos.ProfileFamily] in
theorem pressure_volume_ball {d : ℕ} (hd : 1 ≤ d) (x : Space d) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball x R) = ENNReal.ofReal (R^d * pressureBallMass d) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  rw [Measure.addHaar_ball volume x hR,finrank_euclideanSpace,Fintype.card_fin,
    ENNReal.ofReal_mul (pow_nonneg hR _),pressureBallMass,ENNReal.ofReal_toReal measure_ball_lt_top.ne]

theorem pressure_kernel_lower {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    {x : Space d} (hx : ‖x‖ ≤ 4*R) :
    ((5*R)^d * pressureBallMass d)⁻¹ ≤ spatialKernel R x := by
  have hpos : 0 < (5*R)^d * pressureBallMass d := mul_pos (pow_pos (by positivity) _) (pressureBallMass_pos d)
  have hden : (∫ y : Space d, spatialBump R y) ≤ (5*R)^d*pressureBallMass d := by
    have hI : Integrable ((ball (0 : Space d) (5*R)).indicator (fun _ => (1:ℝ))) :=
      (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
    have h := integral_mono (pressure_bump_integrable (d:=d) hR) hI
      (fun y => by
        by_cases hy : y ∈ ball (0 : Space d) (5*R)
        · rw [indicator_of_mem hy]
          unfold spatialBump
          linarith [(pressure_switch_bounds (‖y‖/R-4)).1]
        · rw [indicator_of_notMem hy,pressure_bump_zero hR]
          simpa [mem_ball,dist_zero_right,not_lt] using hy)
    rw [integral_indicator measurableSet_ball,integral_const,Measure.real,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,pressure_volume_ball hd _ (by positivity),
      ENNReal.toReal_ofReal hpos.le,smul_eq_mul,mul_one] at h
    exact h
  unfold spatialKernel
  rw [pressure_bump_one hR hx,one_div]
  exact (inv_le_inv₀ hpos (pressure_bump_integral_pos (d:=d) hR)).2 hden

theorem pressure_projection_le {d : ℕ} (P : CoordinateProj d) (z : Pos) :
    ‖projection P z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ i : Fin d, ‖z (P i)‖^2) ≤ ∑ j : Fin 3, ‖z j‖^2
  rw [← Finset.sum_map Finset.univ P (fun j => ‖z j‖^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)

theorem pressure_projection_sub {d : ℕ} (P : CoordinateProj d) (x y : Pos) :
    projection P (x-y) = projection P x-projection P y := by
  ext i
  rfl

noncomputable def pressureCubeCorner (R : ℝ) (offset : Pos) (Q : Frame) : Pos :=
    offset + R • frameVec Q

theorem pressure_cube_corner_dist (R : ℝ) (hR : 0 < R) (offset x : Pos) (Q : Frame)
    (hQ : cubeIndex R offset x = Q) :
    ‖x-pressureCubeCorner R offset Q‖ ≤ 2*R := by
  have hcoord (i : Fin 3) : 0 ≤ (x-pressureCubeCorner R offset Q) i ∧
      (x-pressureCubeCorner R offset Q) i < R := by
    have he : ⌊(x i-offset i)/R⌋ = Q i := congrFun hQ i
    obtain ⟨hl,hu⟩ := Int.floor_eq_iff.mp he
    have hl' := (le_div_iff₀ hR).mp hl
    have hu' := (div_lt_iff₀ hR).mp hu
    change 0 ≤ x i-(offset i+R*(Q i:ℝ)) ∧ x i-(offset i+R*(Q i:ℝ)) < R
    constructor <;> nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  have hh (i : Fin 3) : ‖(x-pressureCubeCorner R offset Q) i‖^2 ≤ R^2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hcoord i).1]
    exact (sq_le_sq₀ (hcoord i).1 hR.le).mpr (hcoord i).2.le
  nlinarith [hh 0,hh 1,hh 2]

noncomputable def pressureCubeCenter {d : ℕ} (P : CoordinateProj d) (R τ : ℝ)
    (offset : Pos) (b Q : Frame) : Space d :=
    projection P (pressureCubeCorner R offset Q-τ • frameVec b)

theorem pressure_cubeLabel_facts {n : ℕ} (a : StressPaths n) (H τ R : ℝ)
    (offset : Pos) (b Q : Frame) (i : Fin n) (hi : i ∈ cubeLabels a H τ R offset b Q) :
    cubeIndex R offset (a.x (τ/H) i)=Q ∧ ‖scaledV a H τ i-frameVec b‖ ≤ 5 := by
  classical
  exact (Finset.mem_filter.mp hi).2

theorem pressure_cubeLabel_spatial {n d : ℕ} (a : StressPaths n)
    (P : CoordinateProj d) (H τ R : ℝ) (hR : 0 < R)
    (offset : Pos) (b Q : Frame) (i : Fin n) (hi : i ∈ cubeLabels a H τ R offset b Q)
    (y : Space d) (hy : y ∈ ball (pressureCubeCenter P R τ offset b Q) R) :
    ‖y-spaceCoord (frameZ a P H τ b i)‖ ≤ 3*R := by
  have hQ := (pressure_cubeLabel_facts a H τ R offset b Q i hi).1
  have hh := pressure_cube_corner_dist R hR offset (a.x (τ/H) i) Q hQ
  have he : spaceCoord (frameZ a P H τ b i) =
      projection P (a.x (τ/H) i-τ • frameVec b) := by
    unfold frameZ spaceCoord
    ext j
    change spaceTimeVector τ _ j.succ = _
    rw [pressure_spaceTime_apply]
    rfl
  have hC : ‖spaceCoord (frameZ a P H τ b i)-pressureCubeCenter P R τ offset b Q‖ ≤ 2*R := by
    rw [he,pressureCubeCenter,← pressure_projection_sub]
    have hsub : (a.x (τ/H) i-τ • frameVec b)-
      (pressureCubeCorner R offset Q-τ • frameVec b) =
        a.x (τ/H) i-pressureCubeCorner R offset Q := by abel
    rw [hsub]
    exact (pressure_projection_le P _).trans hh
  have hy' : ‖y-pressureCubeCenter P R τ offset b Q‖ < R := hy
  have h := norm_sub_le (y-pressureCubeCenter P R τ offset b Q)
      (spaceCoord (frameZ a P H τ b i)-pressureCubeCenter P R τ offset b Q)
  have heq : y-pressureCubeCenter P R τ offset b Q-
        (spaceCoord (frameZ a P H τ b i)-pressureCubeCenter P R τ offset b Q) =
        y-spaceCoord (frameZ a P H τ b i) := by abel
  rw [heq] at h
  linarith

theorem pressure_norm_chord_bound {d : ℕ} (x y z : Space d) (C u : ℝ)
    (hu : u ∈ Icc 0 1) (hx : ‖z-x‖ ≤ C) (hy : ‖z-y‖ ≤ C) :
    ‖z-chord u x y‖ ≤ C := by
  have he : z-chord u x y = (1-u) • (z-y)+u • (z-x) := by
    unfold chord
    module
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1,abs_of_nonneg (sub_nonneg.mpr hu.2)]
  calc
    _ ≤ (1-u)*C+u*C := add_le_add (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu.2))
      (mul_le_mul_of_nonneg_left hx hu.1)
    _ = C := by ring

theorem pressure_cubeLabel_chord_spatial {n d : ℕ} (a : StressPaths n)
    (P : CoordinateProj d) (H τ R : ℝ) (hR : 0 < R)
    (offset : Pos) (b Q : Frame) (i j : Fin n)
    (hi : i ∈ cubeLabels a H τ R offset b Q) (hj : j ∈ cubeLabels a H τ R offset b Q)
    (y : Space d) (hy : y ∈ ball (pressureCubeCenter P R τ offset b Q) R)
    (u : ℝ) (hu : u ∈ Icc 0 1) :
    ‖y-spaceCoord (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))‖ ≤ 3*R := by
  rw [pressure_spaceCoord_chord]
  exact pressure_norm_chord_bound _ _ _ _ _ hu
    (pressure_cubeLabel_spatial a P H τ R hR offset b Q i hi y hy)
    (pressure_cubeLabel_spatial a P H τ R hR offset b Q j hj y hy)

theorem pressure_velocityWeight_lower (v : Pos) (hv : ‖v‖ ≤ 5) :
    Real.exp (-Real.sqrt 26) ≤ velocityWeight v := by
  unfold velocityWeight
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply Real.sqrt_le_sqrt
  nlinarith [norm_nonneg v]

theorem pressure_cubeLabel_psi {n : ℕ} (a : StressPaths n) (H τ R : ℝ)
    (offset : Pos) (b Q : Frame) (i j : Fin n)
    (hi : i ∈ cubeLabels a H τ R offset b Q) (hj : j ∈ cubeLabels a H τ R offset b Q) :
    stressPsi (scaledW a H τ i j) = 1 := by
  have hi' := (pressure_cubeLabel_facts a H τ R offset b Q i hi).2
  have hj' := (pressure_cubeLabel_facts a H τ R offset b Q j hj).2
  unfold stressPsi scaledW
  rw [smoothSwitch_eq_smoothTransition, Real.smoothTransition.zero_of_nonpos]
  · ring
  · have h := norm_sub_le (scaledV a H τ i-frameVec b) (scaledV a H τ j-frameVec b)
    have he : scaledV a H τ i-frameVec b-(scaledV a H τ j-frameVec b) =
        scaledV a H τ i-scaledV a H τ j := by abel
    rw [he] at h
    linarith

theorem pressure_cubeLabel_velocity_chord {n : ℕ} (a : StressPaths n) (H τ R : ℝ)
    (offset : Pos) (b Q : Frame) (i j : Fin n)
    (hi : i ∈ cubeLabels a H τ R offset b Q) (hj : j ∈ cubeLabels a H τ R offset b Q)
    (u : ℝ) (hu : u ∈ Icc 0 1) :
    ‖chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b‖ ≤ 5 := by
  rw [norm_sub_rev]
  apply pressure_norm_chord_bound _ _ _ _ _ hu
  · rw [norm_sub_rev]; exact (pressure_cubeLabel_facts a H τ R offset b Q i hi).2
  · rw [norm_sub_rev]; exact (pressure_cubeLabel_facts a H τ R offset b Q j hj).2

noncomputable def pressureCubeCoeff (d : ℕ) (R : ℝ) : ℝ :=
  Real.exp (-Real.sqrt 26) * ((5*R)^d*pressureBallMass d)⁻¹

theorem pressureCubeCoeff_pos (d : ℕ) {R : ℝ} (hR : 0 < R) : 0 < pressureCubeCoeff d R := by
  unfold pressureCubeCoeff
  exact mul_pos (Real.exp_pos _) (inv_pos.mpr (mul_pos (pow_pos (by positivity) _) (pressureBallMass_pos d)))

theorem pressure_cubeLabel_kinetic_coeff {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (hd : 1 ≤ d) (H τ R : ℝ) (hR : 0 < R) (offset : Pos) (b Q : Frame)
    (i : Fin n) (hi : i ∈ cubeLabels a H τ R offset b Q)
    (y : Space d) (hy : y ∈ ball (pressureCubeCenter P R τ offset b Q) R) :
    pressureCubeCoeff d R ≤ frameChi a H τ b i *
      spatialKernel R (y-spaceCoord (frameZ a P H τ b i)) := by
  unfold pressureCubeCoeff frameChi
  exact mul_le_mul (pressure_velocityWeight_lower _ (pressure_cubeLabel_facts a H τ R offset b Q i hi).2)
    (pressure_kernel_lower hd hR ((pressure_cubeLabel_spatial a P H τ R hR offset b Q i hi y hy).trans (by linarith)))
    (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by positivity) _) (pressureBallMass_pos d).le)) (Real.exp_nonneg _)

theorem pressure_cubeLabel_pressure_coeff {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj d) (hd : 1 ≤ d) (H τ R : ℝ) (hR : 0 < R)
    (offset : Pos) (b Q : Frame) (i j : Fin n)
    (hi : i ∈ cubeLabels a H τ R offset b Q) (hj : j ∈ cubeLabels a H τ R offset b Q)
    (y : Space d) (hy : y ∈ ball (pressureCubeCenter P R τ offset b Q) R) :
    pressureCubeCoeff d R * scaledStress p a H τ i j ≤
      stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
        (∫ u in Icc 0 1, velocityWeight
          (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b) *
          spatialKernel R (y-spaceCoord (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)))) := by
  rw [pressure_cubeLabel_psi a H τ R offset b Q i j hi hj,one_mul,mul_comm (pressureCubeCoeff d R)]
  apply mul_le_mul_of_nonneg_left _ (pressure_scaledStress_nonneg p a hp H τ i j)
  have hc : Continuous (fun u : ℝ => velocityWeight
          (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b) *
          spatialKernel R (y-spaceCoord (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)))) := by
    have h1 : Continuous (fun u : ℝ => chord u (scaledV a H τ i) (scaledV a H τ j)) := by unfold chord; fun_prop
    have h2 : Continuous (fun u : ℝ => chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) := by unfold chord; fun_prop
    exact (pressure_velocityWeight_cont.comp (h1.sub continuous_const)).mul
      ((pressure_kernel_continuous R).comp (continuous_const.sub (pressure_spaceCoord_cont.comp h2)))
  have hh := setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
    (hc.continuousOn.integrableOn_Icc (μ:=volume)) measurableSet_Icc
    (fun u hu => show pressureCubeCoeff d R ≤ _ from
      mul_le_mul (pressure_velocityWeight_lower _ (pressure_cubeLabel_velocity_chord a H τ R offset b Q i j hi hj u hu))
        (pressure_kernel_lower hd hR ((pressure_cubeLabel_chord_spatial a P H τ R hR offset b Q i j hi hj y hy u hu).trans
          (by linarith))) (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by positivity) _) (pressureBallMass_pos d).le)) (Real.exp_nonneg _))
  simpa [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,Real.volume_Icc] using hh

theorem pressure_psd_partition {d : ℕ} {ι κ : Type*} (L : Finset ι) (T : Finset κ)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ i ∈ L, PSD (M i))
    (α β : ι → ℝ) (hα : ∀ i ∈ L, 0 ≤ α i)
    (sel : κ → ι → Prop) [DecidableRel sel]
    (hunique : ∀ i ∈ L, ∀ q q', sel q i → sel q' i → q=q')
    (hle : ∀ i ∈ L, ∀ q ∈ T, sel q i → β i ≤ α i) :
    PSD ((∑ i ∈ L, α i • M i) -
      (∑ q ∈ T, ∑ i ∈ L, (if sel q i then β i else 0) • M i)) := by
  classical
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply pressure_PSD_sum
  intro i hi
  rw [← Finset.sum_smul, ← sub_smul]
  apply pressure_PSD_smul (hM i hi)
  apply sub_nonneg.mpr
  by_cases h : ∃ q ∈ T, sel q i
  · obtain ⟨q,hq,hsel⟩ := h
    rw [Finset.sum_eq_single q]
    · simpa [hsel] using hle i hi q hq hsel
    · intro q' hq' hne
      exact if_neg (fun h' => hne (hunique i hi q' q h' hsel))
    · exact fun hn => (hn hq).elim
  · have hz : ∀ q ∈ T, ¬ sel q i := fun q hq hsel => h ⟨q,hq,hsel⟩
    rw [Finset.sum_eq_zero (fun q hq => if_neg (hz q hq))]
    exact hα i hi

theorem pressure_cubeLabel_unique {n : ℕ} (a : StressPaths n) (H τ R : ℝ)
    (offset : Pos) (b Q Q' : Frame) (i : Fin n)
    (hi : i ∈ cubeLabels a H τ R offset b Q)
    (hi' : i ∈ cubeLabels a H τ R offset b Q') : Q=Q' :=
  (pressure_cubeLabel_facts a H τ R offset b Q i hi).1.symm.trans
    (pressure_cubeLabel_facts a H τ R offset b Q' i hi').1

noncomputable def pressurePairCoeff {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ R : ℝ) (b : Frame) (y : Space d)
    (i j : Fin n) : ℝ :=
  stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
    (∫ u in Icc 0 1, velocityWeight
      (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b) *
      spatialKernel R (y-spaceCoord (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))))

theorem pressurePairCoeff_nonneg {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj d) (H τ R : ℝ) (b : Frame) (y : Space d)
    (i j : Fin n) : 0 ≤ pressurePairCoeff p a P H τ R b y i j := by
  unfold pressurePairCoeff
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (pressure_switch_bounds _).2)
    (pressure_scaledStress_nonneg p a hp H τ i j))
    (integral_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (pressure_kernel_nonneg _ _))

theorem pressure_sum_mem {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (S : Finset ι) (f : ι → M) : (∑ i ∈ S, f i) = ∑ i, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

theorem pressure_cube_partition {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj d) (hd : 1 ≤ d) (H s τ R : ℝ) (hR : 0 < R)
    (hτ : τ ∈ Icc 0 (H*s)) (offset : Pos) (b : Frame) (y : Space d) (T : Finset Frame) :
    PSD (projectedStress p a P H s R b (spaceTimeVector τ y) -
      ∑ Q ∈ T, if y ∈ ball (pressureCubeCenter P R τ offset b Q) R then
        pressureCubeCoeff d R • cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q) else 0) := by
  classical
  let sel (Q : Frame) (i : Fin n) := i ∈ cubeLabels a H τ R offset b Q ∧
    y ∈ ball (pressureCubeCenter P R τ offset b Q) R
  let selP (Q : Frame) (ij : Fin n × Fin n) :=
    sel Q ij.1 ∧ ij.2 ∈ cubeLabels a H τ R offset b Q ∧ ij.1 < ij.2
  let α (i : Fin n) := frameChi a H τ b i * spatialKernel R
      (y-spaceCoord (frameZ a P H τ b i))
  let β (ij : Fin n × Fin n) := if ij.1 < ij.2 then pressurePairCoeff p a P H τ R b y ij.1 ij.2 else 0
  have hk := pressure_psd_partition Finset.univ T
    (fun i => outerMatrix (frameH a P H τ b i)) (fun i _ => pressure_PSD_outer _) α
    (fun _ => pressureCubeCoeff d R) (fun i _ => mul_nonneg (Real.exp_nonneg _) (pressure_kernel_nonneg _ _))
    sel (fun i _ q q' h h' => pressure_cubeLabel_unique a H τ R offset b q q' i h.1 h'.1)
    (fun i _ q _ h => pressure_cubeLabel_kinetic_coeff a P hd H τ R hR offset b q i h.1 y h.2)
  have hp' := pressure_psd_partition Finset.univ T
    (fun ij => outerMatrix (frameP a P H τ ij.1 ij.2)) (fun ij _ => pressure_PSD_outer _) β
    (fun ij => pressureCubeCoeff d R * scaledStress p a H τ ij.1 ij.2)
    (fun ij _ => by unfold β; split <;> (first | exact pressurePairCoeff_nonneg p a hp P H τ R b y _ _ | exact le_rfl))
    selP (fun ij _ q q' h h' => pressure_cubeLabel_unique a H τ R offset b q q' ij.1 h.1.1 h'.1.1)
    (fun ij _ q _ h => by
      unfold β; rw [if_pos h.2.2]; exact pressure_cubeLabel_pressure_coeff p a hp P hd H τ R hR offset b q ij.1 ij.2 h.1.1 h.2.1 y h.1.2)
  have h := pressure_PSD_add hk hp'
  -- Recombine the two disjoint partitions in the exact frozen cube matrix.
  have hraw : projectedStress p a P H s R b (spaceTimeVector τ y) =
      (∑ i, α i • outerMatrix (frameH a P H τ b i)) +
      ∑ ij : Fin n × Fin n, β ij • outerMatrix (frameP a P H τ ij.1 ij.2) := by
    unfold projectedStress
    dsimp only
    rw [show timeCoord (spaceTimeVector τ y)=τ by unfold timeCoord; rw [pressure_spaceTime_apply]; rfl]
    rw [if_pos hτ]
    have he : spaceCoord (spaceTimeVector τ y)=y := by
      ext k
      change spaceTimeVector τ y k.succ=y k
      rw [pressure_spaceTime_apply]
      rfl
    rw [he,Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show Finset.Ioi i = Finset.univ.filter (fun j => i < j) from by ext j; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j <;> simp [β,hij,pressurePairCoeff]
  have hcube (Q : Frame) :
      (if y ∈ ball (pressureCubeCenter P R τ offset b Q) R then
        pressureCubeCoeff d R • cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q) else 0) =
      (∑ i, (if sel Q i then pressureCubeCoeff d R else 0) • outerMatrix (frameH a P H τ b i)) +
      ∑ ij : Fin n × Fin n, (if selP Q ij then pressureCubeCoeff d R*scaledStress p a H τ ij.1 ij.2 else 0) •
        outerMatrix (frameP a P H τ ij.1 ij.2) := by
    unfold cubeMatrix
    rw [Fintype.sum_prod_type]
    by_cases hy : y ∈ ball (pressureCubeCenter P R τ offset b Q) R
    · rw [if_pos hy,smul_add,Finset.smul_sum]
      simp only [sel,selP,hy,and_true]
      congr 1
      · rw [pressure_sum_mem (cubeLabels a H τ R offset b Q)]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ cubeLabels a H τ R offset b Q <;> simp [hi]
      · rw [Finset.smul_sum]
        simp_rw [Finset.smul_sum]
        rw [pressure_sum_mem (cubeLabels a H τ R offset b Q)]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ cubeLabels a H τ R offset b Q
        · rw [if_pos hi]
          simp only [hi,true_and]
          rw [Finset.sum_filter,pressure_sum_mem (cubeLabels a H τ R offset b Q)]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ cubeLabels a H τ R offset b Q <;> by_cases hij : i < j <;>
            simp [hj,hij,smul_smul]
        · simp [hi]
    · simp only [if_neg hy,selP,sel,hy,and_false,false_and,if_false,zero_smul]
      simp
  rw [hraw]
  simp_rw [hcube,Finset.sum_add_distrib]
  convert h using 1
  abel

theorem pressure_cube_det_pointwise {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj d) (hd : 1 ≤ d) (H s τ R : ℝ) (hR : 0 < R)
    (hτ : τ ∈ Icc 0 (H*s)) (offset : Pos) (b : Frame) (y : Space d) (T : Finset Frame) :
    (∑ Q ∈ T, if y ∈ ball (pressureCubeCenter P R τ offset b Q) R then
      ENNReal.ofReal (pressureCubeCoeff d R^(1+1/(d:ℝ)) *
        (cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ))) else 0) ≤
    ENNReal.ofReal ((projectedStress p a P H s R b (spaceTimeVector τ y)).det^(1/(d:ℝ))) := by
  let C (Q : Frame) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    if y ∈ ball (pressureCubeCenter P R τ offset b Q) R then
      pressureCubeCoeff d R • cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q) else 0
  have hC Q : PSD (C Q) := by
    unfold C
    split
    · exact pressure_PSD_smul (pressure_cubeMatrix_PSD p a hp P H τ b _) (pressureCubeCoeff_pos d hR).le
    · exact pressure_PSD_zero
  have hm := pressure_det_mono hd _ _ (pressure_PSD_sum T C fun q _ => hC q)
    (pressure_cube_partition p a hp P hd H s τ R hR hτ offset b y T)
  have hsum := (pressure_det_sum_le hd T C fun q _ => hC q).trans hm
  have hnonneg (Q : Frame) : 0 ≤ (C Q).det^(1/(d:ℝ)) :=
    Real.rpow_nonneg (pressure_PSD_det_nonneg (hC Q)) _
  -- use ofReal on the real inequality, and identify the summands.
  have he (Q : Frame) : ENNReal.ofReal ((C Q).det^(1/(d:ℝ))) =
      if y ∈ ball (pressureCubeCenter P R τ offset b Q) R then
        ENNReal.ofReal (pressureCubeCoeff d R^(1+1/(d:ℝ)) *
          (cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ))) else 0 := by
    unfold C
    split
    · rw [pressure_det_smul hd _ (pressure_cubeMatrix_PSD p a hp P H τ b _) _
        (pressureCubeCoeff_pos d hR).le]
    · simp only [Matrix.det_zero, ENNReal.ofReal_eq_zero]
      exact le_of_eq (Real.zero_rpow (by positivity : (1/(d:ℝ)) ≠ 0))
  have h' := ENNReal.ofReal_le_ofReal hsum
  rw [ENNReal.ofReal_sum_of_nonneg (fun Q _ => hnonneg Q)] at h'
  simpa only [he] using h'

noncomputable def pressureCubeFactor (d : ℕ) : ℝ :=
    (pressureCubeCoeff d 1)^(1+1/(d:ℝ))*pressureBallMass d

theorem pressureCubeFactor_pos (d : ℕ) : 0 < pressureCubeFactor d :=
    mul_pos (Real.rpow_pos_of_pos (pressureCubeCoeff_pos d zero_lt_one) _) (pressureBallMass_pos d)

theorem pressureCubeFactor_scaling {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    (pressureCubeCoeff d R)^(1+1/(d:ℝ))*(R^d*pressureBallMass d) =
      pressureCubeFactor d/R := by
  have hcoeff : pressureCubeCoeff d R = pressureCubeCoeff d 1 * (R^d)⁻¹ := by
    unfold pressureCubeCoeff
    rw [mul_one,mul_pow]
    have h1 : (5:ℝ)^d ≠ 0 := by positivity
    have h2 : R^d ≠ 0 := by positivity
    have h3 := (pressureBallMass_pos d).ne'
    field_simp
  rw [hcoeff,Real.mul_rpow (pressureCubeCoeff_pos d zero_lt_one).le (by positivity),
    Real.inv_rpow (by positivity),← Real.rpow_natCast,← Real.rpow_mul hR.le]
  have he : (d:ℝ)*(1+1/(d:ℝ))=(d:ℝ)+1 := by
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hd)
    field_simp
  rw [he,Real.rpow_add hR,Real.rpow_natCast,Real.rpow_one]
  unfold pressureCubeFactor
  have h2 : R^d ≠ 0 := by positivity
  field_simp

theorem pressure_cube_det_finite_integral {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj d) (hd : 1 ≤ d) (H s τ R : ℝ) (hR : 0 < R)
    (hτ : τ ∈ Icc 0 (H*s)) (offset : Pos) (b : Frame) (T : Finset Frame) :
    ENNReal.ofReal (pressureCubeFactor d/R) *
      (∑ Q ∈ T, ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
    ∫⁻ y, ENNReal.ofReal ((projectedStress p a P H s R b (spaceTimeVector τ y)).det^(1/(d:ℝ))) := by
  have h := lintegral_mono (μ:=volume) (pressure_cube_det_pointwise p a hp P hd H s τ R hR hτ offset b · T)
  let F (Q : Frame) := ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))
  let C := ENNReal.ofReal (pressureCubeCoeff d R^(1+1/(d:ℝ)))
  have hfun : ∀ Q : Frame, Measurable (fun y => (ball (pressureCubeCenter P R τ offset b Q) R).indicator
      (fun _ => C*F Q) y) := fun Q => measurable_const.indicator measurableSet_ball
  have he (y : Space d) (Q : Frame) :
      (if y ∈ ball (pressureCubeCenter P R τ offset b Q) R then
        ENNReal.ofReal (pressureCubeCoeff d R^(1+1/(d:ℝ)) *
          (cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ))) else 0) =
      (ball (pressureCubeCenter P R τ offset b Q) R).indicator (fun _ => C*F Q) y := by
    unfold C F
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (pressureCubeCoeff_pos d hR).le _)]
    rfl
  simp_rw [he] at h
  rw [lintegral_finsetSum _ (fun Q _ => hfun Q)] at h
  simp_rw [lintegral_indicator measurableSet_ball,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,pressure_volume_ball hd _ hR.le] at h
  have hC : C * ENNReal.ofReal (R^d*pressureBallMass d) =
      ENNReal.ofReal (pressureCubeFactor d/R) := by
    unfold C
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (pressureCubeCoeff_pos d hR).le _),pressureCubeFactor_scaling hd hR]
  have heq : (∑ Q ∈ T, C * F Q * ENNReal.ofReal (R^d*pressureBallMass d)) =
      ENNReal.ofReal (pressureCubeFactor d/R) * ∑ Q ∈ T, F Q := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q _
    rw [← hC]
    ac_rfl
  rw [heq] at h
  exact h

theorem pressure_cube_det_tsum_integral {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj d) (hd : 1 ≤ d) (H s τ R : ℝ) (hR : 0 < R)
    (hτ : τ ∈ Icc 0 (H*s)) (offset : Pos) (b : Frame) :
    ENNReal.ofReal (pressureCubeFactor d/R) *
      (∑' Q : Frame, ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
    ∫⁻ y, ENNReal.ofReal ((projectedStress p a P H s R b (spaceTimeVector τ y)).det^(1/(d:ℝ))) := by
  rw [tsum_eq_iSup_sum,ENNReal.mul_iSup]
  exact iSup_le fun T => pressure_cube_det_finite_integral p a hp P hd H s τ R hR hτ offset b T

end RepulsiveChaos
