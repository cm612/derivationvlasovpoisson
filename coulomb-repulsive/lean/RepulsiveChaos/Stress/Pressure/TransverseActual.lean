module
public import RepulsiveChaos.Stress.Pressure.TransverseGrid
public import RepulsiveChaos.Stress.Pressure.BudgetScalars

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

noncomputable def pressureTransverseShell {n : ℕ} (p : StressParams) (a : StressPaths n)
    (u t : ℝ) (i j : Fin n) : ℝ :=
  if u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then
    Real.sqrt (scaledStress p a 1 t i j)*‖pressureScaledPerp a 1 t i j‖ else 0

theorem pressure_transverseShell_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n)
    (u t : ℝ) (i j : Fin n) : 0 ≤ pressureTransverseShell p a u t i j := by
  unfold pressureTransverseShell
  split <;> positivity

theorem pressure_transverseShell_aemeasurable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) (i j : Fin n) (hij : i ≠ j) :
    AEMeasurable (fun t => pressureTransverseShell p a u t i j) (volume.restrict (Icc 0 s)) := by
  have hH := pressure_speed_one p ha.valid
  have hHs : 0 ≤ 1*s := by simpa using hs.1
  have hr := (pressure_scaledR_cont p a ha 1 s hH hs i j).comp_continuous
    (pressureClamp_cont 1 s) (pressureClamp_mem hHs)
  have hv (i : Fin n) := (pressure_scaledV_cont p a ha 1 s hH hs i).comp_continuous
    (pressureClamp_cont 1 s) (pressureClamp_mem hHs)
  have hV : Continuous (fun t => scaledW a 1 (pressureClamp 1 s t) i j) := (hv i).sub (hv j)
  have hn := (pressure_scaledN_cont p a ha 1 s hH hs i j hij).comp_continuous
    (pressureClamp_cont 1 s) (pressureClamp_mem hHs)
  have hS := (pressure_scaledStress_cont p a ha 1 s hH hs i j hij).comp_continuous
    (pressureClamp_cont 1 s) (pressureClamp_mem hHs)
  have hP : Continuous (fun t => pressureScaledPerp a 1 (pressureClamp 1 s t) i j) := by
    unfold pressureScaledPerp
    exact hV.sub ((hV.inner (𝕜:=ℝ) hn).smul hn)
  have hm : Measurable (fun t => pressureTransverseShell p a u (pressureClamp 1 s t) i j) := by
    unfold pressureTransverseShell
    apply ((hS.sqrt.mul hP.norm).measurable).ite _ measurable_const
    have hmr : Measurable (fun t => relR a (pressureClamp 1 s t) i j) := by
      simpa [scaledR,Function.comp_def] using hr.measurable
    have hmv : Measurable (fun t => ‖relV a (pressureClamp 1 s t) i j‖) := by
      simpa [scaledW,scaledV,relV] using hV.norm.measurable
    exact (measurableSet_lt measurable_const hmr).inter
      ((measurableSet_le hmr measurable_const).inter (measurableSet_le hmv measurable_const))
  apply hm.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
  rw [pressureClamp_eq (show t ∈ Icc 0 (1*s) by simpa using ht)]

theorem pressure_transverseShell_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) (hu : 0 < u) (C : ℝ) (hC : 0 ≤ C)
    (hCube : ∀ k : Fin 3, ∀ offset : Pos, (∫⁻ τ in Icc 0 s, ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) 1 τ b (cubeLabels a 1 τ (4*u) offset b Q)).det^(1/(2:ℝ)))) ≤
      ENNReal.ofReal (C*(4*u)*(stressJReal p a s)^(3/2:ℝ))) :
    IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a u t i j) (Icc 0 s) ∧
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a u t i j) ≤
      144*C*u*(stressJReal p a s)^(3/2:ℝ) := by
  have hnon (t : ℝ) : 0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a u t i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pressure_transverseShell_nonneg p a u t i j
  have hmeas : AEMeasurable (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a u t i j)
      (volume.restrict (Icc 0 s)) := by
    apply Finset.aemeasurable_fun_sum
    intro i _
    apply Finset.aemeasurable_fun_sum
    intro j hj
    exact pressure_transverseShell_aemeasurable p a ha s hs u i j (Finset.mem_Ioi.mp hj).ne
  have hh := pressure_transverse_grid_time p a ha 1 s (4*u) (by positivity)
    (pressure_speed_one p ha.valid) hs C hC (by simpa using hCube)
    (pressureTransverseShell p a u)
    (fun τ _ => pressure_transverseShell_nonneg p a u τ)
    (fun τ _ i j => by unfold pressureTransverseShell; split <;> first | rfl | positivity)
    (fun τ _ i j h => by
      unfold pressureTransverseShell at h
      split at h
      · rename_i hh
        simpa [scaledW,scaledV,relV] using hh.2.2
      · exact (lt_irrefl _ h).elim)
    (fun τ _ i j h => by
      unfold pressureTransverseShell at h
      split at h
      · rename_i hh
        simpa [scaledR] using hh.2.1
      · exact (lt_irrefl _ h).elim)
  rw [one_mul] at hh
  have he (t : ℝ) : (∑ i, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (pressureTransverseShell p a u t i j)) =
      ENNReal.ofReal (∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a u t i j) := by
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => pressure_transverseShell_nonneg p a u t _ j),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => pressure_transverseShell_nonneg p a u t i j)]
  simp_rw [he] at hh
  have hi : IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, pressureTransverseShell p a u t i j) (Icc 0 s) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hnon)).mp
      (ne_of_lt (lt_of_le_of_lt hh ENNReal.ofReal_lt_top))
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnon)] at hh
  have hJ : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hh' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  linarith

end RepulsiveChaos
