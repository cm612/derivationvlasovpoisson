module

public import RieszChaos.ProofsB.ShlL2Kernel
public import RieszChaos.ProofsB.ShellVisits

/-!
# Centring field bound (input to M1 sup and L², TeX eq:shell)

`|E_r(x)| ≤ C r^{3-α}` for the shell centring field `E_r = ∫ ρ_s(y) K_r(x - y) dy`, using the
bounded spatial density and the shell kernel bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

theorem shl_centre_field_le {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : 0 < α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ‖shellRieszField α χ r f s x‖ ≤ C * r ^ (3 - α) := by
  obtain ⟨R, hR0, hR⟩ := exists_spatialDensity_bound hbase.toC2
  set c : ℝ := volume.real (Metric.closedBall (0 : Pos) 1) with hc
  refine ⟨R * 2 ^ α * 8 * c, by positivity, ?_⟩
  intro r hr s hs x
  unfold shellRieszField
  have hpt : ∀ y : Pos, ‖spatialDensity f s y • shellRieszKernel α χ r (x - y)‖ ≤
      (R * (2 ^ α * r ^ (-α))) * (Metric.closedBall x (2 * r)).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    rw [norm_smul, Real.norm_eq_abs]
    have hK := shl_shell_kernel_le hα hχ hr (x - y)
    have hρ := hR s hs y
    by_cases hy : y ∈ Metric.closedBall x (2 * r)
    · rw [indicator_of_mem hy]
      have hd : ‖x - y‖ ≤ 2 * r := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        rw [norm_sub_rev]; exact hy
      rw [if_pos hd] at hK
      rw [mul_one]
      exact mul_le_mul hρ hK (norm_nonneg _) hR0
    · rw [indicator_of_notMem hy, mul_zero]
      have hd : ¬ ‖x - y‖ ≤ 2 * r := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        rw [norm_sub_rev]; exact hy
      rw [if_neg hd] at hK
      have := mul_le_mul hρ hK (norm_nonneg _) hR0
      rw [mul_zero] at this
      exact this
  have hint : Integrable (fun y : Pos => (R * (2 ^ α * r ^ (-α))) *
      (Metric.closedBall x (2 * r)).indicator (fun _ => (1 : ℝ)) y) := by
    refine Integrable.const_mul ?_ _
    exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top.ne))
  calc ‖∫ y : Pos, spatialDensity f s y • shellRieszKernel α χ r (x - y)‖
      ≤ ∫ y : Pos, ‖spatialDensity f s y • shellRieszKernel α χ r (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : Pos, (R * (2 ^ α * r ^ (-α))) *
          (Metric.closedBall x (2 * r)).indicator (fun _ => (1 : ℝ)) y :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) hint
          (Eventually.of_forall hpt)
    _ = R * (2 ^ α * r ^ (-α)) * volume.real (Metric.closedBall x (2 * r)) := by
        rw [integral_const_mul, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
          smul_eq_mul, mul_one]
    _ = R * (2 ^ α * r ^ (-α)) * ((2 * r) ^ 3 * c) := by
        congr 1
        have hvol := Measure.addHaar_closedBall' (volume : Measure Pos) x
          (by positivity : (0 : ℝ) ≤ 2 * r)
        rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
        simp [hc, measureReal_def, finrank_euclideanSpace_fin]
    _ = (R * 2 ^ α * 8 * c) * r ^ (3 - α) := by
        have hp : r ^ (3 - α) = r ^ (3 : ℝ) * r ^ (-α) := by
          rw [sub_eq_add_neg, Real.rpow_add hr]
        have h3 : r ^ (3 : ℝ) = r ^ (3 : ℕ) := by norm_cast
        rw [hp, h3]
        ring

end RieszChaos.ProofsB
