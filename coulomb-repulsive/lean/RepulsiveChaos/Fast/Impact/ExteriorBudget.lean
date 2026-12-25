module
public import RepulsiveChaos.Fast.Count.Exterior

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- P6.4: charge time-integrated exterior acceleration to the active row estimate. -/
theorem omega_exterior_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
      ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.Ioi i, ∑' e : ℝ × ℝ,
        (if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e then
          ENNReal.ofReal ((e.2 - e.1) * ∫ τ in Icc e.1 e.2, (‖a.f (τ / H) i‖ + ‖a.f (τ / H) j‖) / H ^ 2)
        else 0) ≤ ENNReal.ofReal (C * Real.sqrt (ell p H * p.k) * budgetE a s / H) := by
  obtain ⟨C,hC,h⟩ := active_exterior_pair_integral_bound
  refine ⟨C,hC,?_⟩
  intro n p a ha H s rho c hH hs hrho hc hc1
  refine le_trans ?_ (h p a ha H s rho c hH hs hrho hc hc1)
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  let g (τ : ℝ) := (‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2
  have hg : Measurable g :=
    (((ha.ext_meas i).comp (measurable_id.div_const H)).norm.add
      ((ha.ext_meas j).comp (measurable_id.div_const H)).norm).div_const _
  let w (e : ℝ × ℝ) := e.2-e.1
  have heq := retained_tsum_swap a H s rho i j (fastPassage p a H c i j) w g hg
  simp_rw [activeFastDuration_as_integral] 
  rw [← heq]
  apply ENNReal.tsum_le_tsum
  intro e
  by_cases he : retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e
  · rw [if_pos he,if_pos he]
    change ENNReal.ofReal (w e*(∫ t in Icc e.1 e.2,g t)) ≤ _
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr he.1.1.2.1.le)]
    exact mul_le_mul_right (fastExterior_lintegral_ge_integral g _ (fun t => by dsimp [g]; positivity)) _
  · simp [he]

end RepulsiveChaos
