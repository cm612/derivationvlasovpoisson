module
public import RepulsiveChaos.Stress.Pressure.Line

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_speed_one (p : StressParams) (hp : p.Valid) : speedScale p 1 := by
  refine ⟨0,by norm_num,le_rfl,?_⟩
  have hN : 1 ≤ (p.N:ℝ) := by exact_mod_cast (show 1 ≤ p.N from Nat.le_trans (by decide : 1 ≤ 2) hp.1)
  have hD : 0 ≤ p.D := hp.2.2.2.1.le
  have h := Real.one_le_rpow hN hD
  linarith

theorem pressure_integral_rescale (H s : ℝ) (hH : 0 < H) (hs : 0 ≤ s) (f : ℝ → ℝ) :
    (∫ τ in Icc 0 (H*s), f (τ/H)) = H*(∫ t in Icc 0 s, f t) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (mul_nonneg hH.le hs),
    intervalIntegral.integral_comp_div f hH.ne',zero_div,mul_comm H s,mul_div_cancel_right₀ _ hH.ne',
    intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc,smul_eq_mul]

theorem pressure_scaledW_norm {n : ℕ} (a : StressPaths n) (H τ : ℝ) (hH : 0 < H)
    (i j : Fin n) : ‖scaledW a H τ i j‖ = ‖relV a (τ/H) i j‖/H := by
  unfold scaledW scaledV relV
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hH.le),div_eq_mul_inv,mul_comm]
  rfl

noncomputable def pressurePhysicalDensity {n : ℕ} (a : StressPaths n) (H u t : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ H then (‖relV a t i j‖/H)^2 else 0

theorem pressure_physicalDensity_scale {n : ℕ} (a : StressPaths n) (H u τ : ℝ) (hH : 0 < H) :
    (∑ i, ∑ j ∈ Finset.Ioi i, if scaledR a H τ i j ≤ u ∧ ‖scaledW a H τ i j‖ ≤ 1 then
      ‖scaledW a H τ i j‖^2 else 0) = pressurePhysicalDensity a H u (τ/H) := by
  unfold pressurePhysicalDensity
  simp_rw [pressure_scaledW_norm a H τ hH,div_le_iff₀ hH,one_mul,scaledR]
  rfl

theorem pressure_physicalDensity_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H u s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) :
    IntegrableOn (pressurePhysicalDensity a H u) (Icc 0 s) := by
  let cl (t : ℝ) := max 0 (min t s)
  have hc : Continuous cl := by unfold cl; fun_prop
  have hm t : cl t ∈ Icc 0 p.T := ⟨le_max_left _ _,max_le (by linarith [hs.2, hs.1]) ((min_le_right _ _).trans hs.2)⟩
  have hx i := (ha.continuous_x i).comp_continuous hc hm
  have hv i := (ha.continuous_v i).comp_continuous hc hm
  have hf : Measurable (fun t => pressurePhysicalDensity a H u (cl t)) := by
    unfold pressurePhysicalDensity
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    have hr : Continuous (fun t => relR a (cl t) i j) := ((hx i).sub (hx j)).norm
    have hV : Continuous (fun t => ‖relV a (cl t) i j‖) := ((hv i).sub (hv j)).norm
    exact ((hV.div_const H).pow 2).measurable.ite
      ((measurableSet_le hr.measurable measurable_const).inter (measurableSet_le hV.measurable measurable_const))
      measurable_const
  have hmeas : AEMeasurable (pressurePhysicalDensity a H u) (volume.restrict (Icc 0 s)) := by
    apply hf.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
    rw [show cl t = t by unfold cl; rw [min_eq_left ht.2,max_eq_right ht.1]]
  apply (integrableOn_const (C:=(n:ℝ)^2) isCompact_Icc.measure_ne_top).mono'
    hmeas.aestronglyMeasurable
  filter_upwards with t
  have h0 : 0 ≤ pressurePhysicalDensity a H u t := by
    unfold pressurePhysicalDensity
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> positivity
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  unfold pressurePhysicalDensity
  calc
    _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i h
        have hh : ‖relV a t i j‖/H ≤ 1 := (div_le_iff₀ hH).2 (by simpa using h.2)
        nlinarith [div_nonneg (norm_nonneg (relV a t i j)) hH.le]
      · norm_num
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (1:ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp)
    _ = _ := by simp [pow_two]

theorem pressure_line_physical_close {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s u : ℝ) (hu : 0 < u) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos,
      (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ (4*u) offset b Q)).det)) ≤
      ENNReal.ofReal (C*(4*u)*(stressJReal p a s)^2)) :
    H*(∫ t in Icc 0 s, pressurePhysicalDensity a H u t) ≤ 48*C*u*(stressJReal p a s)^2 := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH.choose_spec.2.1
  have h := pressure_scaled_close_bound p a ha H s u hu hH hs C hC hCube
  simp_rw [pressure_physicalDensity_scale a H u _ hH0] at h
  rwa [pressure_integral_rescale H s hH0 hs.1] at h

theorem pressure_line_fast_shell {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s u : ℝ) (hu : 0 < u) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos,
      (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b (cubeLabels a H τ (4*u) offset b Q)).det)) ≤
      ENNReal.ofReal (C*(4*u)*(stressJReal p a s)^2)) :
    (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
      if relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H then ‖relV a t i j‖ else 0) ≤
      96*C*u*(stressJReal p a s)^2 := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH.choose_spec.2.1
  have hphys := pressure_line_physical_close p a ha H s u hu hH hs C hC hCube
  have hi := (pressure_physicalDensity_integrable p a ha H u s hH0 hs).const_mul (2*H)
  let f (t : ℝ) := ∑ i, ∑ j ∈ Finset.Ioi i,
      if relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H then ‖relV a t i j‖ else 0
  have hf0 (t : ℝ) : 0 ≤ f t := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> positivity
  have hf (t : ℝ) : f t ≤ 2*H*pressurePhysicalDensity a H u t := by
    unfold f pressurePhysicalDensity
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hh : relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H
    · rw [if_pos hh,if_pos ⟨hh.1,hh.2.2⟩]
      have hv : H/2 < ‖relV a t i j‖ := hh.2.1
      have h1 : H*‖relV a t i j‖ ≤ 2*‖relV a t i j‖^2 := by nlinarith [mul_nonneg (norm_nonneg (relV a t i j)) (sub_nonneg.mpr hv.le)]
      field_simp
      nlinarith
    · rw [if_neg hh]
      split <;> positivity
  have h := integral_mono_of_nonneg (Filter.Eventually.of_forall hf0) hi (Filter.Eventually.of_forall hf)
  change (∫ t in Icc 0 s, f t) ≤ _
  rw [integral_const_mul] at h
  linarith

end RepulsiveChaos
