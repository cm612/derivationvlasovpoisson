module

public import RepulsiveChaos.Infra.Scales
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
namespace RepulsiveChaos.LongEnd
open Filter

theorem log_power_absorb (A ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (logScale N) ^ A ≤ (N : ℝ) ^ ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt A
  obtain ⟨C, hC, hbound⟩ := log_power_small k (ε / 2) (by positivity)
  have hpow : Tendsto (fun N : ℕ => (N:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpow.eventually_ge_atTop C)
  refine ⟨max 2 N₀, fun N hN => ?_⟩
  have h2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 1 ≤ logScale N := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 2 * (N : ℝ))).2
    have hh : (2:ℝ) ≤ N := by exact_mod_cast h2
    linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ logScale N ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hk.le
    _ ≤ C * (N:ℝ)^(ε/2) := by
      rw [Real.rpow_natCast]
      exact hbound N (by omega)
    _ ≤ (N:ℝ)^(ε/2) * (N:ℝ)^(ε/2) :=
      mul_le_mul_of_nonneg_right (hN₀ N ((le_max_right _ _).trans hN)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

end RepulsiveChaos.LongEnd
