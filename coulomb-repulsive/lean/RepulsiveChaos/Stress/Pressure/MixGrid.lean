module
public import RepulsiveChaos.Stress.Pressure.MixCore

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_sameTriple_mass (R : ℝ) (hR : 0 < R) (x y z : Pos)
    (hy : ‖x-y‖ ≤ R/8) (hz : ‖x-z‖ ≤ R/8) :
    ENNReal.ofReal (R^3/4) ≤ volume (pressureGridBox R ∩
      ({o | cubeIndex R o x=cubeIndex R o y} ∩ {o | cubeIndex R o x=cubeIndex R o z})) := by
  let X : Fin 3 → Pos := ![x,y,z]
  have hxz : ‖y-z‖ ≤ R/4 := by
    calc
      ‖y-z‖ = ‖(y-x)+(x-z)‖ := by congr 1; abel
      _ ≤ ‖y-x‖+‖x-z‖ := norm_add_le _ _
      _ ≤ R/4 := by rw [norm_sub_rev y x]; linarith
  have hdiam (i j : Fin 3) : ‖X i-X j‖ ≤ R/4 := by
    fin_cases i <;> fin_cases j <;> simp [X, norm_sub_rev] <;> linarith
  have h := grid_translation_mass_proof R hR 3 (by norm_num) X hdiam
  apply h.trans (measure_mono ?_)
  intro o ho
  exact ⟨ho.1,by simpa [X] using ho.2 0 1,by simpa [X] using ho.2 0 2⟩

theorem pressure_grid_triple_integral (R : ℝ) (hR : 0 < R) (x y z : Pos) (w : ℝ)
    (hw0 : 0 ≤ w) (hw : 0 < w → ‖x-y‖ ≤ R/8 ∧ ‖x-z‖ ≤ R/8) :
    ENNReal.ofReal (R^3/4)*ENNReal.ofReal w ≤
      ∫⁻ o in pressureGridBox R, ENNReal.ofReal
        (if cubeIndex R o x=cubeIndex R o y ∧ cubeIndex R o x=cubeIndex R o z then w else 0) := by
  by_cases h : 0 < w
  · let A := {o | cubeIndex R o x=cubeIndex R o y} ∩ {o | cubeIndex R o x=cubeIndex R o z}
    have hm : MeasurableSet A := (pressure_sameCube_meas R x y).inter (pressure_sameCube_meas R x z)
    have he : (fun o : Pos => ENNReal.ofReal
        (if cubeIndex R o x=cubeIndex R o y ∧ cubeIndex R o x=cubeIndex R o z then w else 0)) =
        A.indicator (fun _ => ENNReal.ofReal w) := by
      funext o
      by_cases ho : cubeIndex R o x=cubeIndex R o y ∧ cubeIndex R o x=cubeIndex R o z
      · rw [if_pos ho,Set.indicator_of_mem (show o ∈ A from ho)]
      · rw [if_neg ho,Set.indicator_of_notMem (show o ∉ A from ho),ENNReal.ofReal_zero]
    rw [he,lintegral_indicator hm,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Measure.restrict_apply hm,inter_comm,mul_comm]
    exact mul_le_mul_right (pressure_sameTriple_mass R hR x y z (hw h).1 (hw h).2) _
  · have hwz : w=0 := le_antisymm (le_of_not_gt h) hw0
    simp [hwz]

theorem pressure_triple_grid_slice {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H τ R : ℝ) (hR : 0 < R) (ht : τ/H ∈ Icc 0 p.T)
    (w : Fin n → Fin n → Fin n → ℝ) (hw0 : ∀ i j l, 0 ≤ w i j l)
    (hw : ∀ i j l, w i j l ≤ if i ≠ j then scaledStress p a H τ i j else 0)
    (hW : ∀ i j l, 0 < w i j l → ‖scaledW a H τ i j‖ ≤ 1 ∧ ‖scaledW a H τ i l‖ ≤ 1)
    (hR' : ∀ i j l, 0 < w i j l → scaledR a H τ i j ≤ R/8 ∧ scaledR a H τ i l ≤ R/8) :
    ENNReal.ofReal (R^3/4) * (∑ i, ∑ j, ∑ l, ENNReal.ofReal (w i j l)) ≤
      ∫⁻ o in pressureGridBox R, 2*(∑ k : Fin 3, ∑' b : Frame, ∑' Q : Frame,
        ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ R o b Q)).det)) := by
  have hm (i j l : Fin n) : Measurable (fun o : Pos => ENNReal.ofReal
      (if cubeIndex R o (a.x (τ/H) i)=cubeIndex R o (a.x (τ/H) j) ∧
        cubeIndex R o (a.x (τ/H) i)=cubeIndex R o (a.x (τ/H) l) then w i j l else 0)) := by
    apply Measurable.ennreal_ofReal
    exact measurable_const.ite ((pressure_sameCube_meas R _ _).inter (pressure_sameCube_meas R _ _)) measurable_const
  have h := lintegral_mono (μ:=volume.restrict (pressureGridBox R))
    (fun o => pressure_triple_pointwise p a ha H τ R ht o w hw0 hw hW)
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun l _ => hm i j l)] at h
  simp_rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ fun l _ => hm _ j l),
    lintegral_finsetSum _ (fun l _ => hm _ _ l)] at h
  refine le_trans ?_ h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro l _
  exact pressure_grid_triple_integral R hR _ _ _ (w i j l) (hw0 i j l) (hR' i j l)

theorem pressure_triple_grid_time {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s R : ℝ) (hR : 0 < R) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos, (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ R offset b Q)).det)) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^2))
    (w : ℝ → Fin n → Fin n → Fin n → ℝ)
    (hw0 : ∀ τ ∈ Icc 0 (H*s), ∀ i j l, 0 ≤ w τ i j l)
    (hw : ∀ τ ∈ Icc 0 (H*s), ∀ i j l, w τ i j l ≤ if i ≠ j then scaledStress p a H τ i j else 0)
    (hW : ∀ τ ∈ Icc 0 (H*s), ∀ i j l, 0 < w τ i j l →
      ‖scaledW a H τ i j‖ ≤ 1 ∧ ‖scaledW a H τ i l‖ ≤ 1)
    (hR' : ∀ τ ∈ Icc 0 (H*s), ∀ i j l, 0 < w τ i j l →
      scaledR a H τ i j ≤ R/8 ∧ scaledR a H τ i l ≤ R/8) :
    (∫⁻ τ in Icc 0 (H*s), ∑ i, ∑ j, ∑ l, ENNReal.ofReal (w τ i j l)) ≤
      ENNReal.ofReal (24*C*R*(stressJReal p a s)^2) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 (H*s))
  let ν : Measure Pos := volume.restrict (pressureGridBox R)
  let F (k : Fin 3) (q : ℝ × Pos) := ∑' b : Frame, ∑' Q : Frame, ENNReal.ofReal
    ((cubeMatrix p a (pressureAxis k) H q.1 b (cubeLabels a H q.1 R q.2 b Q)).det)
  have hm (k : Fin 3) : AEMeasurable (F k) (μ.prod ν) := by
    apply AEMeasurable.tsum
    intro b
    apply AEMeasurable.tsum
    intro Q
    simpa [F,μ] using pressure_cube_det_product_aemeasurable p a ha (pressureAxis k) H s R hH hs b Q ν
  have hmeas : AEMeasurable (fun q => 2*(∑ k, F k q)) (μ.prod ν) := by
    apply aemeasurable_const.mul
    convert (Finset.aemeasurable_sum Finset.univ fun k _ => hm k) using 1
    funext q
    simp
  have hswap : (∫⁻ τ, ∫⁻ o, 2*(∑ k, F k (τ,o)) ∂ν ∂μ) =
      ∫⁻ o, ∫⁻ τ, 2*(∑ k, F k (τ,o)) ∂μ ∂ν :=
    (lintegral_prod _ hmeas).symm.trans (lintegral_prod_symm _ hmeas)
  have hH0 : 0 < H := zero_lt_one.trans_le hH.choose_spec.2.1
  have hpos : 0 < R^3/4 := by positivity
  have hinner (o : Pos) : (∫⁻ τ, 2*(∑ k, F k (τ,o)) ∂μ) ≤
      ENNReal.ofReal (6*C*R*(stressJReal p a s)^2) := by
    have hmf (k : Fin 3) : AEMeasurable (fun τ => F k (τ,o)) μ := by
      apply AEMeasurable.tsum
      intro b
      apply AEMeasurable.tsum
      intro Q
      simpa using pressure_cube_det_aemeasurable p a ha (pressureAxis k) H s R hH hs o b Q
    rw [lintegral_const_mul' _ _ (by norm_num),lintegral_finsetSum' _ (fun k _ => hmf k)]
    calc
      _ ≤ 2*(∑ k : Fin 3, ENNReal.ofReal (C*R*(stressJReal p a s)^2)) :=
        mul_le_mul_right (Finset.sum_le_sum fun k _ => hCube k o) _
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
          show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
        congr 1
        simp
        ring
  have hlow : ENNReal.ofReal (R^3/4) *
      (∫⁻ τ, ∑ i, ∑ j, ∑ l, ENNReal.ofReal (w τ i j l) ∂μ) ≤
      ENNReal.ofReal (6*C*R*(stressJReal p a s)^2) * ENNReal.ofReal (R^3) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ τ, ∫⁻ o, 2*(∑ k, F k (τ,o)) ∂ν ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ hτ
        have ht : τ/H ∈ Icc 0 p.T :=
          ⟨div_nonneg hτ.1 hH0.le, ((div_le_iff₀ hH0).2 (by linarith [hτ.2])).trans hs.2⟩
        exact pressure_triple_grid_slice p a ha H τ R hR ht _ (hw0 τ hτ) (hw τ hτ) (hW τ hτ) (hR' τ hτ)
      _ = _ := hswap
      _ ≤ ∫⁻ o, ENNReal.ofReal (6*C*R*(stressJReal p a s)^2) ∂ν := lintegral_mono hinner
      _ = _ := by
        rw [lintegral_const]
        unfold ν
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,pressureGridBox_volume R hR]
  have hdiv : (∫⁻ τ, ∑ i, ∑ j, ∑ l, ENNReal.ofReal (w τ i j l) ∂μ) ≤
      (ENNReal.ofReal (6*C*R*(stressJReal p a s)^2)*ENNReal.ofReal (R^3))/ENNReal.ofReal (R^3/4) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rwa [mul_comm])
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hpos] at hdiv
  convert hdiv using 2
  field_simp
  ring

end RepulsiveChaos
