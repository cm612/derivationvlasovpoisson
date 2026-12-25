module
public import RepulsiveChaos.Stress.Pressure.CubeBound

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureClamp (H s τ : ℝ) : ℝ := max 0 (min τ (H*s))

theorem pressureClamp_cont (H s : ℝ) : Continuous (pressureClamp H s) := by
  unfold pressureClamp
  fun_prop

theorem pressureClamp_mem {H s : ℝ} (h : 0 ≤ H*s) (τ : ℝ) :
    pressureClamp H s τ ∈ Icc 0 (H*s) := ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem pressureClamp_eq {H s τ : ℝ} (hτ : τ ∈ Icc 0 (H*s)) :
    pressureClamp H s τ = τ := by
  unfold pressureClamp
  rw [min_eq_left hτ.2,max_eq_right hτ.1]

theorem pressure_cubeLabel_clamp_meas {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s R : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (offset : Pos) (b Q : Frame) (i : Fin n) :
    MeasurableSet {τ : ℝ | i ∈ cubeLabels a H (pressureClamp H s τ) R offset b Q} := by
  have hHs : 0 ≤ H*s := mul_nonneg (by linarith [hH.choose_spec.2.1]) hs.1
  have hx : Continuous (fun τ : ℝ => a.x (pressureClamp H s τ/H) i) :=
    (ha.continuous_x i).comp_continuous ((pressureClamp_cont H s).div_const H)
      (fun τ => pressure_scaled_time_mem p H s hH hs (pressureClamp_mem hHs τ))
  have hv : Continuous (fun τ : ℝ => scaledV a H (pressureClamp H s τ) i) :=
    (pressure_scaledV_cont p a ha H s hH hs i).comp_continuous
      (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hvel : MeasurableSet {τ : ℝ | ‖scaledV a H (pressureClamp H s τ) i-frameVec b‖ ≤ 5} :=
    measurableSet_le (hv.sub continuous_const).norm.measurable measurable_const
  have hcoord (k : Fin 3) : MeasurableSet {τ : ℝ |
      ⌊(a.x (pressureClamp H s τ/H) i k-offset k)/R⌋ = Q k} := by
    have hcont : Continuous (fun τ => (a.x (pressureClamp H s τ/H) i k - offset k)/R) :=
      (((PiLp.continuous_apply _ _ k).comp hx).sub continuous_const).div_const R
    rw [show {τ : ℝ | ⌊(a.x (pressureClamp H s τ/H) i k-offset k)/R⌋ = Q k} =
      (fun τ => (a.x (pressureClamp H s τ/H) i k-offset k)/R) ⁻¹' Ico (Q k:ℝ) (Q k+1) from by
        ext τ; simp [Int.floor_eq_iff]]
    exact measurableSet_Ico.preimage hcont.measurable
  have hpos : MeasurableSet {τ : ℝ | cubeIndex R offset (a.x (pressureClamp H s τ/H) i)=Q} := by
    rw [show {τ : ℝ | cubeIndex R offset (a.x (pressureClamp H s τ/H) i)=Q} =
      ⋂ k : Fin 3, {τ : ℝ | ⌊(a.x (pressureClamp H s τ/H) i k-offset k)/R⌋ = Q k} from by
        ext τ; simp [cubeIndex,funext_iff]]
    exact MeasurableSet.iInter hcoord
  convert hpos.inter hvel using 1
  ext τ
  simp [cubeLabels]

theorem pressure_cubeMatrix_clamp_entry_meas {n d : ℕ} (p : StressParams)
    (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (offset : Pos) (b Q : Frame)
    (k l : Fin (d+1)) : Measurable (fun τ => cubeMatrix p a P H (pressureClamp H s τ) b
      (cubeLabels a H (pressureClamp H s τ) R offset b Q) k l) := by
  have hHs : 0 ≤ H*s := mul_nonneg (by linarith [hH.choose_spec.2.1]) hs.1
  have hmem := pressure_cubeLabel_clamp_meas p a ha H s R hH hs offset b Q
  have houter {f : ℝ → Space (d+1)} (hf : Continuous f) :
      Measurable (fun τ => outerMatrix (f τ) k l) :=
    (((PiLp.continuous_apply _ _ k).comp hf).mul ((PiLp.continuous_apply _ _ l).comp hf)).measurable
  have hHh i := (pressure_frameH_cont p a ha P H s hH hs b i).comp_continuous
    (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hP i j (hij : i ≠ j) := (pressure_frameP_cont p a ha P H s hH hs i j hij).comp_continuous
    (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hS i j (hij : i ≠ j) := (pressure_scaledStress_cont p a ha H s hH hs i j hij).comp_continuous
    (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have he (τ : ℝ) :
      cubeMatrix p a P H (pressureClamp H s τ) b
        (cubeLabels a H (pressureClamp H s τ) R offset b Q) k l =
      (∑ i, if i ∈ cubeLabels a H (pressureClamp H s τ) R offset b Q then
        outerMatrix (frameH a P H (pressureClamp H s τ) b i) k l else 0) +
      ∑ i, ∑ j, if i < j then
        if i ∈ cubeLabels a H (pressureClamp H s τ) R offset b Q ∧
          j ∈ cubeLabels a H (pressureClamp H s τ) R offset b Q then
          scaledStress p a H (pressureClamp H s τ) i j *
            outerMatrix (frameP a P H (pressureClamp H s τ) i j) k l else 0 else 0 := by
    unfold cubeMatrix
    simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    congr 1
    · exact pressure_sum_mem _ _
    · rw [pressure_sum_mem (cubeLabels a H (pressureClamp H s τ) R offset b Q)]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ cubeLabels a H (pressureClamp H s τ) R offset b Q
      · rw [if_pos hi,Finset.sum_filter,pressure_sum_mem (cubeLabels a H (pressureClamp H s τ) R offset b Q)]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ cubeLabels a H (pressureClamp H s τ) R offset b Q <;> by_cases hij : i < j <;> simp [hi,hj,hij]
      · simp [hi]
  simp_rw [he]
  apply Measurable.add
  · apply Finset.measurable_sum
    intro i _
    exact (houter (hHh i)).ite (hmem i) measurable_const
  · apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    by_cases hij : i < j
    · simp only [if_pos hij]
      exact ((hS i j (ne_of_lt hij)).measurable.mul (houter (hP i j (ne_of_lt hij)))).ite
        ((hmem i).inter (hmem j)) measurable_const
    · simp [hij]

theorem pressure_cube_det_aemeasurable {n d : ℕ} (p : StressParams)
    (a : StressPaths n) (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (offset : Pos) (b Q : Frame) :
    AEMeasurable (fun τ => ENNReal.ofReal ((cubeMatrix p a P H τ b
      (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) (volume.restrict (Icc 0 (H*s))) := by
  have hdet : Measurable (fun τ => (cubeMatrix p a P H (pressureClamp H s τ) b
      (cubeLabels a H (pressureClamp H s τ) R offset b Q)).det) := by
    simp_rw [Matrix.det_apply]
    apply Finset.measurable_sum
    intro σ _
    simp only [Units.smul_def,zsmul_eq_mul]
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      pressure_cubeMatrix_clamp_entry_meas p a ha P H s R hH hs offset b Q (σ i) i)
  apply ((Real.continuous_rpow_const (q:=1/(d:ℝ)) (by positivity)).measurable.comp hdet).ennreal_ofReal.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ hτ
  change ENNReal.ofReal ((cubeMatrix p a P H (pressureClamp H s τ) b (cubeLabels a H (pressureClamp H s τ) R offset b Q)).det^(1/(d:ℝ))) = _
  rw [pressureClamp_eq hτ]

end RepulsiveChaos
