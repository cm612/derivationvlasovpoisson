module
public import RepulsiveChaos.Stress.Pressure.CubeMeasure
public import RepulsiveChaos.Stress.Pressure.Translate

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

theorem pressure_projected_det_measurable {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame) :
    Measurable (fun z => ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ)))) := by
  classical
  have hdet : Measurable (fun z => (projectedStress p a P H s R b z).det) := by
    simp_rw [Matrix.det_apply]
    apply Finset.measurable_sum
    intro σ _
    simp only [Units.smul_def,zsmul_eq_mul]
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      pressure_entry_measurable p a ha P H s R hH hs hR b (σ i) i)
  exact ((Real.continuous_rpow_const (by positivity)).measurable.comp hdet).ennreal_ofReal

theorem pressure_det_lintegral_time {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (b : Frame) :
    (∫⁻ τ in Icc 0 (H*s), ∫⁻ y, ENNReal.ofReal
      ((projectedStress p a P H s R b (spaceTimeVector τ y)).det^(1/(d:ℝ)))) ≤
    ∫⁻ z, ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ))) := by
  have hF := pressure_projected_det_measurable p a ha P H s R hH hs hR b
  have hcomp := hF.comp pressure_spaceTime_cont.measurable
  change Measurable (fun q : ℝ × Space d => ENNReal.ofReal ((projectedStress p a P H s R b (spaceTimeVector q.1 q.2)).det^(1/(d:ℝ)))) at hcomp
  have he := ((pressureCoordinates_preserving d).symm (pressureCoordinates d)).lintegral_comp_emb
    (pressureCoordinates d).symm.measurableEmbedding (fun z => ENNReal.ofReal
      ((projectedStress p a P H s R b z).det^(1/(d:ℝ))))
  simp only [pressureCoordinates_symm_apply] at he
  change (∫⁻ q : ℝ × Space d, ENNReal.ofReal ((projectedStress p a P H s R b (spaceTimeVector q.1 q.2)).det^(1/(d:ℝ))) ∂(volume.prod volume)) = _ at he
  rw [lintegral_prod _ hcomp.aemeasurable] at he
  rw [← he]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

theorem pressure_cube_frame_integral {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (hd : 1 ≤ d) (H s R : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hR : 0 < R) (offset : Pos) :
    ENNReal.ofReal (pressureCubeFactor d/R) *
      (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
        ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
    ∑' b : Frame, ∫⁻ z, ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ))) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hfun (b : Frame) : Measurable (fun τ => ∫⁻ y, ENNReal.ofReal
      ((projectedStress p a P H s R b (spaceTimeVector τ y)).det^(1/(d:ℝ)))) := by
    exact ((pressure_projected_det_measurable p a ha P H s R hH hs hR b).comp
      pressure_spaceTime_cont.measurable).lintegral_prod_right'
  calc
    _ ≤ ∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∫⁻ y, ENNReal.ofReal
        ((projectedStress p a P H s R b (spaceTimeVector τ y)).det^(1/(d:ℝ))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ hτ
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun b =>
        pressure_cube_det_tsum_integral p a ha.valid P hd H s τ R hR hτ offset b
    _ ≤ _ := by
      rw [lintegral_tsum (fun b => (hfun b).aemeasurable)]
      exact ENNReal.tsum_le_tsum (pressure_det_lintegral_time p a ha P H s R hH hs hR)

theorem pressure_frame_power_sum {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (hd : d=1 ∨ d=2) (H s C : ℝ) (hC : 0 ≤ C) (hH : speedScale p H)
    (hJ : stressJ p a s < ⊤) :
    (∑' b : Frame, ENNReal.ofReal (C*((frameActionSup p a P H s b).toReal)^(1+1/(d:ℝ)))) ≤
    ENNReal.ofReal (C*(stressJReal p a s)^(1+1/(d:ℝ))) := by
  let J := stressJReal p a s
  let B (b : Frame) := (frameActionSup p a P H s b).toReal
  have hd0 : 0 < (d:ℝ) := by rcases hd with rfl|rfl <;> norm_num
  have hB b : 0 ≤ B b := ENNReal.toReal_nonneg
  have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
  have hBJ (b : Frame) : B b ≤ J := ENNReal.toReal_mono hJ.ne
    (pressure_frameActionSup_le p a P hd H s hH b)
  have he (x : ℝ) (hx : 0 ≤ x) : x^(1+1/(d:ℝ)) = x*x^(1/(d:ℝ)) := by
    rw [Real.rpow_add' hx (by positivity),Real.rpow_one]
  have hterm (b : Frame) : ENNReal.ofReal (C*(B b)^(1+1/(d:ℝ))) ≤
      ENNReal.ofReal (C*J^(1/(d:ℝ)))*frameActionSup p a P H s b := by
    have h := pressure_frameActionSup_ne_top p a P hd H s hH b hJ
    rw [← ENNReal.ofReal_toReal h,← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg hJ0 _))]
    apply ENNReal.ofReal_le_ofReal
    change C*(B b)^(1+1/(d:ℝ)) ≤ C*J^(1/(d:ℝ))*B b
    rw [he _ (hB b)]
    have hl := Real.rpow_le_rpow (hB b) (hBJ b) (by positivity : 0 ≤ 1/(d:ℝ))
    calc
      _ ≤ C*(B b*J^(1/(d:ℝ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (hB b)) hC
      _ = _ := by ring
  calc
    _ ≤ ∑' b : Frame, ENNReal.ofReal (C*J^(1/(d:ℝ)))*frameActionSup p a P H s b :=
      ENNReal.tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (C*J^(1/(d:ℝ)))*stressJ p a s := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (pressure_action_tsum_le p a P hd H s hH) _
    _ = _ := by
      rw [← ENNReal.ofReal_toReal hJ.ne,← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg hJ0 _))]
      congr 1
      change C*J^(1/(d:ℝ))*J = C*J^(1+1/(d:ℝ))
      rw [he _ hJ0]
      ring

theorem pressure_cube_bound_of_input
    (hDet : ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s R, (d=1 ∨ d=2) →
      speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
      ∀ b : Frame,
        (∫⁻ z, ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ)))) ≤
          ENNReal.ofReal (C*((frameActionSup p a P H s b).toReal)^(1+1/(d:ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R offset, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(1+1/(d:ℝ))) := by
  obtain ⟨C,hC,hDet⟩ := hDet
  let C' := max (C/pressureCubeFactor 1) (C/pressureCubeFactor 2)
  have hC' : 0 < C' := (div_pos hC (pressureCubeFactor_pos 1)).trans_le (le_max_left _ _)
  refine ⟨C',hC',?_⟩
  intro n d p a ha P H s R offset hd hH hs hR hJ
  have hd1 : 1 ≤ d := by rcases hd with rfl|rfl <;> norm_num
  have h := (pressure_cube_frame_integral p a ha P hd1 H s R hH hs hR offset).trans
    ((ENNReal.tsum_le_tsum (hDet p a ha P H s R hd hH hs hR hJ)).trans
      (pressure_frame_power_sum p a P hd H s C hC.le hH hJ))
  have hpos := div_pos (pressureCubeFactor_pos d) hR
  let A := ENNReal.ofReal (pressureCubeFactor d/R)
  have hA0 : A ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
  have hAt : A ≠ ⊤ := ENNReal.ofReal_ne_top
  have h' : (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
      ENNReal.ofReal (C*(stressJReal p a s)^(1+1/(d:ℝ))) / A :=
    (ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hAt)).mpr (by rwa [mul_comm])
  change _ ≤ ENNReal.ofReal (C*(stressJReal p a s)^(1+1/(d:ℝ))) / ENNReal.ofReal (pressureCubeFactor d/R) at h'
  rw [← ENNReal.ofReal_div_of_pos hpos] at h' 
  have hconst : C/pressureCubeFactor d ≤ C' := by
    rcases hd with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc
    _ ≤ ENNReal.ofReal (C/pressureCubeFactor d*R*(stressJReal p a s)^(1+1/(d:ℝ))) := by
      have he : C*(stressJReal p a s)^(1+1/(d:ℝ))/(pressureCubeFactor d/R) =
          C/pressureCubeFactor d*R*(stressJReal p a s)^(1+1/(d:ℝ)) := by
        field_simp
      rwa [he] at h'
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst hR.le) (Real.rpow_nonneg ENNReal.toReal_nonneg _))

end RepulsiveChaos
