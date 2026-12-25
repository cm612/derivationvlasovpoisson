module
public import RepulsiveChaos.Stress.Rest.Growing.Radial
public import RepulsiveChaos.Stress.Rest.Growing.Remainder
public import RepulsiveChaos.Stress.Rest.Growing.RadialAC

/-! # Growing work: integrability of the pair pieces `c(r) K'` and of `θ'(r) r' K` (helpers of `G11`).

`scalarKDeriv` is a.e. equal to the derivative of the absolutely continuous `scalarK`, hence a.e. strongly measurable
(`aestronglyMeasurable_deriv`); the pointwise majorant of `radial_pair_pointwise` is integrable (`pair_acc_integrableOn`,
`pair_trans_integrableOn`), so `|c(r) K'|` is integrable on `[0,T]` (`Integrable.mono'`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- `t ↦ scalarKDeriv` is a.e. strongly measurable on `[0,T]`. -/
theorem scalarKDeriv_aesm {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) (i j : Fin n) (hij : i ≠ j) :
    AEStronglyMeasurable (fun t => scalarKDeriv p g a t i j) (volume.restrict (Icc 0 p.T)) := by
  obtain ⟨hK_ac, hK_d⟩ := scalarK_ac_deriv a ha g hg i j hij
  have hI : volume.restrict (Icc 0 p.T) = volume.restrict (Ioo 0 p.T) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc' (by simp) (by simp)).symm
  rw [hI]
  refine (aestronglyMeasurable_deriv (fun τ => scalarK g a τ i j) _).congr ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hK_d] with τ hτ hmem
  exact (hτ hmem).deriv

/-- `τ ↦ |c(r) K'|` is integrable on `[0,T]` for a pair `i ≠ j` (pointwise majorant of `radial_pair_pointwise`). -/
theorem cKd_integrableOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    {g : ℝ × Phase → ℝ} (hg : StressScore p Cs g) {i j : Fin n} (hij : i ≠ j) :
    IntegrableOn (fun t => |correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j|) (Icc 0 p.T) := by
  obtain ⟨-, -, -, -, -, Cψ, hCψ0, hCψ⟩ := StressChord.stressPsi_facts
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hmaj : IntegrableOn (fun t => corrM * (Cψ + 1) * Cs * p.lam * (stressMu (relR a t i j) *
      (‖dimAccel p a t i‖ + ‖dimAccel p a t j‖)) + corrM * Cs * p.lam / (1 + p.T) +
      2 * corrM * Cs * (dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖)) (Icc 0 p.T) := by
    have h1 := (pair_acc_integrableOn a ha hij).const_mul (corrM * (Cψ + 1) * Cs * p.lam)
    have h2 : IntegrableOn (fun _ : ℝ => corrM * Cs * p.lam / (1 + p.T)) (Icc 0 p.T) :=
      (continuous_const.continuousOn).integrableOn_compact isCompact_Icc
    have h3 := (pair_trans_integrableOn a ha hij).const_mul (2 * corrM * Cs)
    exact (h1.add h2).add h3
  have hcC : ContDiffOn ℝ 1 (correctionC p 1) (Ioi 0) := (correction_primitive_facts p 1 ha.valid one_pos).1
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) :=
    (((ha.continuous_x i).sub (ha.continuous_x j)).norm)
  have hc : ContinuousOn (fun t => correctionC p 1 (relR a t i j)) (Icc 0 p.T) :=
    hcC.continuousOn.comp hR (fun t ht => ha.distinct t ht i j hij)
  have hmeas : AEStronglyMeasurable (fun t => correctionC p 1 (relR a t i j) * scalarKDeriv p g a t i j)
      (volume.restrict (Icc 0 p.T)) :=
    (hc.aestronglyMeasurable measurableSet_Icc).mul (scalarKDeriv_aesm a ha g hg i j hij)
  simp only [← Real.norm_eq_abs]
  refine Integrable.mono' hmaj hmeas.norm ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun t ht => ?_))
  rw [norm_norm]
  exact radial_pair_pointwise ha.valid a ha hg hCψ ht hij

/-- `t ↦ θ'(relR t) ` is continuous on `[0,T]` for a pair `i ≠ j`. -/
theorem theta_pair_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {i j : Fin n}
    (hij : i ≠ j) : ContinuousOn (fun t => deriv stressTheta (relR a t i j)) (Icc 0 p.T) := by
  have hθC : ContDiff ℝ (⊤ : ℕ∞) stressTheta :=
    StressChord.smoothSwitch_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hθd : Continuous (deriv stressTheta) := hθC.continuous_deriv (by simp)
  have hX : ContinuousOn (fun t => relX a t i j) (Icc 0 p.T) := (ha.continuous_x i).sub (ha.continuous_x j)
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := hX.norm
  exact hθd.comp_continuousOn hR

/-- `t ↦ K(t) = scalarK` is continuous on `[0,T]` (absolute continuity). -/
theorem scalarK_continuousOn {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun t => scalarK g a t i j) (Icc 0 p.T) := by
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  obtain ⟨hK_ac, -⟩ := scalarK_ac_deriv a ha g hg i j hij
  exact hK_ac.continuousOn.mono (by rw [uIcc_of_le hT])

end RepulsiveChaos
