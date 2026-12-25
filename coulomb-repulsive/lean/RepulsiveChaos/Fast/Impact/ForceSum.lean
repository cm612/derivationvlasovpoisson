module
public import RepulsiveChaos.Fast.Impact.RotationSum
public import RepulsiveChaos.Fast.Impact.ImpactCharge
public import RepulsiveChaos.Fast.Impact.FastSourceBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- P6.11 under the time integral. -/
theorem forceDirPart_integral_cover {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) :
    (∫⁻ τ in Icc 0 (H*s),forceDirPart p a H s rho c (fun _ _ _ => True) τ) ≤
      (∫⁻ τ in Icc 0 (H*s),forceDirPart p a H s rho c (fun τ i l => scaledR a H τ i l < (p.N:ℝ)⁻¹) τ) +
      (∫⁻ τ in Icc 0 (H*s),forceDirPart p a H s rho c (fun τ i l => 1 < ‖scaledW a H τ i l‖) τ) +
      (∫⁻ τ in Icc 0 (H*s),forceDirPart p a H s rho c
        (fun τ i l => (1/(p.N:ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
          1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1) τ) := by
  let F := forceDirPart p a H s rho c (fun τ i l => scaledR a H τ i l < (p.N:ℝ)⁻¹)
  let G := forceDirPart p a H s rho c (fun τ i l => 1 < ‖scaledW a H τ i l‖)
  let J := forceDirPart p a H s rho c (fun τ i l => (1/(p.N:ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
    1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1)
  have hHs : 0 ≤ H*s := mul_nonneg (by linarith [hH.choose_spec.2.1]) hs.1
  have hr (i l : Fin n) := (pressure_scaledR_cont p a ha H s hH hs i l).comp_continuous (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hv (j : Fin n) := (pressure_scaledV_cont p a ha H s hH hs j).comp_continuous (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hw (i l : Fin n) : Measurable (fun τ => ‖scaledW a H (pressureClamp H s τ) i l‖) := ((hv i).sub (hv l)).norm.measurable
  have hG : AEMeasurable G (volume.restrict (Icc 0 (H*s))) := by
    apply forceDirPart_aemeasurable p a ha H s rho c hH hs
    intro i l
    exact measurableSet_lt measurable_const (hw i l)
  have hJ : AEMeasurable J (volume.restrict (Icc 0 (H*s))) := by
    apply forceDirPart_aemeasurable p a ha H s rho c hH hs
    intro i l
    exact (((measurableSet_le measurable_const (hr i l).measurable).inter
      (measurableSet_lt (hr i l).measurable measurable_const)).union
      (measurableSet_le measurable_const (hr i l).measurable)).inter (measurableSet_le (hw i l) measurable_const)
  change _ ≤ (∫⁻ τ in Icc 0 (H*s),F τ)+(∫⁻ τ in Icc 0 (H*s),G τ)+(∫⁻ τ in Icc 0 (H*s),J τ)
  rw [← lintegral_add_right' F hG,← lintegral_add_right' (fun τ => F τ+G τ) hJ]
  exact lintegral_mono (forceDirPart_cover p a H s rho c)

end RepulsiveChaos
