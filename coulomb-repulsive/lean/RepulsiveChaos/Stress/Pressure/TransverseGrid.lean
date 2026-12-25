module
public import RepulsiveChaos.Stress.Pressure.TransverseCore

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_transverse_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ R : ℝ) (ht : τ/H ∈ Icc 0 p.T) (offset : Pos)
    (w : Fin n → Fin n → ℝ) (hw0 : ∀ i j, 0 ≤ w i j)
    (hw : ∀ i j, w i j ≤ Real.sqrt (scaledStress p a H τ i j)*‖pressureScaledPerp a H τ i j‖)
    (hW : ∀ i j, 0 < w i j → ‖scaledW a H τ i j‖ ≤ 1) :
    (∑ i, ∑ j ∈ Finset.Ioi i,
      ENNReal.ofReal (if cubeIndex R offset (a.x (τ/H) i)=cubeIndex R offset (a.x (τ/H) j)
        then w i j else 0)) ≤
    3*(∑ k : Fin 3, ∑' b : Frame, ∑' Q : Frame, ENNReal.ofReal
      ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/(2:ℝ)))) := by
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
  have hbin (b Q : Frame) : (∑ ij : Fin n × Fin n, F (b,Q) ij) ≤
      3*(∑ k : Fin 3, ENNReal.ofReal
        ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/(2:ℝ)))) := by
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
    have hT := pressure_transverse_cube p a ha H τ ht m
    have hplane := pressure_three_planes_pointwise p a ha.valid H τ b m
    have h₆ : Real.sqrt 6 ≤ 3 := by
      apply (Real.sqrt_le_iff).2
      norm_num
    have hdet (k : Fin 3) : 0 ≤ ((cubeMatrix p a (pressurePlane k) H τ b m).det)^(1/(2:ℝ)) :=
      Real.rpow_nonneg (pressure_PSD_det_nonneg (pressure_cubeMatrix_PSD p a ha.valid _ H τ b m)) _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hdet k),
      show (3:ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), Real.sqrt (scaledStress p a H τ i j)*‖pressureScaledPerp a H τ i j‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hw i j
      _ ≤ _ := hT
      _ ≤ 3 * Real.sqrt (mixedTrace (cubeVel a H τ m) (cubeForce p a H τ m)) :=
        mul_le_mul_of_nonneg_right h₆ (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hplane (by norm_num)
  rw [ENNReal.tsum_prod (f:=fun b Q => ∑ i, F (b,Q) i)]
  calc
    _ ≤ ∑' b : Frame, ∑' Q : Frame, 3*(∑ k : Fin 3, ENNReal.ofReal
        ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/(2:ℝ)))) :=
      ENNReal.tsum_le_tsum fun b => ENNReal.tsum_le_tsum fun Q => hbin b Q
    _ = _ := by
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      let D (k : Fin 3) (b Q : Frame) := ENNReal.ofReal
        ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/(2:ℝ)))
      change (∑' b, ∑' Q, ∑ k, D k b Q) = ∑ k, ∑' b, ∑' Q, D k b Q
      calc
        _ = ∑' b, ∑' Q, ∑' k, D k b Q := by
          congr 1
          funext b
          congr 1
          funext Q
          exact (tsum_fintype (fun k => D k b Q)).symm
        _ = ∑' b, ∑' k, ∑' Q, D k b Q := by
          congr 1
          funext b
          rw [ENNReal.tsum_comm]
        _ = ∑' k, ∑' b, ∑' Q, D k b Q := ENNReal.tsum_comm
        _ = _ := tsum_fintype _

theorem pressure_transverse_grid_slice {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ R : ℝ) (hR : 0 < R) (ht : τ/H ∈ Icc 0 p.T)
    (w : Fin n → Fin n → ℝ) (hw0 : ∀ i j, 0 ≤ w i j)
    (hw : ∀ i j, w i j ≤ Real.sqrt (scaledStress p a H τ i j)*‖pressureScaledPerp a H τ i j‖)
    (hW : ∀ i j, 0 < w i j → ‖scaledW a H τ i j‖ ≤ 1)
    (hR' : ∀ i j, 0 < w i j → scaledR a H τ i j ≤ R/4) :
    ENNReal.ofReal (R^3/4) * (∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (w i j)) ≤
      ∫⁻ offset in pressureGridBox R, 3*(∑ k : Fin 3, ∑' b : Frame, ∑' Q : Frame,
        ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/(2:ℝ)))) := by
  have hm (i j : Fin n) : Measurable (fun y : Pos =>
      ENNReal.ofReal (if cubeIndex R y (a.x (τ/H) i)=cubeIndex R y (a.x (τ/H) j)
        then w i j else 0)) :=
    (measurable_const.ite (pressure_sameCube_meas R _ _) measurable_const).ennreal_ofReal
  have h := lintegral_mono (μ:=volume.restrict (pressureGridBox R))
    (fun offset => pressure_transverse_pointwise p a ha H τ R ht offset w hw0 hw hW)
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hm i j)] at h
  simp_rw [lintegral_finsetSum _ (fun j _ => hm _ j)] at h
  apply le_trans _ h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact pressure_grid_pair_integral R hR _ _ (w i j) (hw0 i j) (hR' i j)

theorem pressure_transverse_grid_time {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s R : ℝ) (hR : 0 < R) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos, (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/(2:ℝ)))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(3/2:ℝ)))
    (w : ℝ → Fin n → Fin n → ℝ)
    (hw0 : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 ≤ w τ i j)
    (hw : ∀ τ ∈ Icc 0 (H*s), ∀ i j, w τ i j ≤ Real.sqrt (scaledStress p a H τ i j)*‖pressureScaledPerp a H τ i j‖)
    (hW : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 < w τ i j →
      ‖scaledW a H τ i j‖ ≤ 1)
    (hR' : ∀ τ ∈ Icc 0 (H*s), ∀ i j, 0 < w τ i j →
      scaledR a H τ i j ≤ R/4) :
    (∫⁻ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (w τ i j)) ≤
      ENNReal.ofReal (36*C*R*(stressJReal p a s)^(3/2:ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 (H*s))
  let ν : Measure Pos := volume.restrict (pressureGridBox R)
  let F (k : Fin 3) (q : ℝ × Pos) := ∑' b : Frame, ∑' Q : Frame, ENNReal.ofReal
    ((cubeMatrix p a (pressurePlane k) H q.1 b (cubeLabels a H q.1 R q.2 b Q)).det^(1/(2:ℝ)))
  have hm (k : Fin 3) : AEMeasurable (F k) (μ.prod ν) := by
    apply AEMeasurable.tsum
    intro b
    apply AEMeasurable.tsum
    intro Q
    simpa [F,μ] using pressure_cube_det_product_aemeasurable p a ha (pressurePlane k) H s R hH hs b Q ν
  have hmeas : AEMeasurable (fun q => 3*(∑ k, F k q)) (μ.prod ν) := by
    apply aemeasurable_const.mul
    convert (Finset.aemeasurable_sum Finset.univ fun k _ => hm k) using 1
    funext q
    simp
  have hswap : (∫⁻ τ, ∫⁻ o, 3*(∑ k, F k (τ,o)) ∂ν ∂μ) =
      ∫⁻ o, ∫⁻ τ, 3*(∑ k, F k (τ,o)) ∂μ ∂ν :=
    (lintegral_prod _ hmeas).symm.trans (lintegral_prod_symm _ hmeas)
  have hH0 : 0 < H := zero_lt_one.trans_le hH.choose_spec.2.1
  have hpos : 0 < R^3/4 := by positivity
  have hJ : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hinner (o : Pos) : (∫⁻ τ, 3*(∑ k, F k (τ,o)) ∂μ) ≤
      ENNReal.ofReal (9*C*R*(stressJReal p a s)^(3/2:ℝ)) := by
    have hmf (k : Fin 3) : AEMeasurable (fun τ => F k (τ,o)) μ := by
      apply AEMeasurable.tsum
      intro b
      apply AEMeasurable.tsum
      intro Q
      simpa using pressure_cube_det_aemeasurable p a ha (pressurePlane k) H s R hH hs o b Q
    rw [lintegral_const_mul' _ _ (by norm_num),lintegral_finsetSum' _ (fun k _ => hmf k)]
    calc
      _ ≤ 3*(∑ k : Fin 3, ENNReal.ofReal (C*R*(stressJReal p a s)^(3/2:ℝ))) :=
        mul_le_mul_right (Finset.sum_le_sum fun k _ => hCube k o) _
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
          show (3:ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
        congr 1
        simp
        ring
  have hlow : ENNReal.ofReal (R^3/4) *
      (∫⁻ τ, ∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (w τ i j) ∂μ) ≤
      ENNReal.ofReal (9*C*R*(stressJReal p a s)^(3/2:ℝ)) * ENNReal.ofReal (R^3) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ τ, ∫⁻ o, 3*(∑ k, F k (τ,o)) ∂ν ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ hτ
        have ht : τ/H ∈ Icc 0 p.T :=
          ⟨div_nonneg hτ.1 hH0.le, ((div_le_iff₀ hH0).2 (by linarith [hτ.2])).trans hs.2⟩
        exact pressure_transverse_grid_slice p a ha H τ R hR ht _ (hw0 τ hτ) (hw τ hτ) (hW τ hτ) (hR' τ hτ)
      _ = _ := hswap
      _ ≤ ∫⁻ o, ENNReal.ofReal (9*C*R*(stressJReal p a s)^(3/2:ℝ)) ∂ν := lintegral_mono hinner
      _ = _ := by
        rw [lintegral_const]
        unfold ν
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,pressureGridBox_volume R hR]
  have hdiv : (∫⁻ τ, ∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (w τ i j) ∂μ) ≤
      (ENNReal.ofReal (9*C*R*(stressJReal p a s)^(3/2:ℝ))*ENNReal.ofReal (R^3))/ENNReal.ofReal (R^3/4) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hpos] at hdiv
  convert hdiv using 2
  field_simp
  ring


end RepulsiveChaos
