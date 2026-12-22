module

public import CoulombCutoff.Long.S4Pair.ShortAverageMeasureCore
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform extension of a large-particle estimate to all positive particle counts. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- Enlarge the single error prefactor even when the sample space and the
set of admissible solutions vary with the particle count. -/
theorem shortAvg_uniform_prefactor {Ω ι : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, ι N → Measure (Ω N)) (hμ : ∀ N i, μ N i univ ≤ 1)
    (bad : ∀ N, ι N → ℝ → Set (Ω N)) (hanti : ∀ N i, Antitone (bad N i))
    {D C : ℝ} (hD : 0 < D) {N₀ : ℕ}
    (hlarge : ∀ N ≥ N₀, ∀ i, μ N i (bad N i C) ≤ ENNReal.ofReal (C * (N : ℝ)^(-D))) :
    ∃ C' : ℝ, C ≤ C' ∧ ∀ N : ℕ, 1 ≤ N → ∀ i,
      μ N i (bad N i C') ≤ ENNReal.ofReal (C' * (N : ℝ)^(-D)) := by
  let C' := max C ((N₀ : ℝ)^D)
  have hc : C ≤ C' := le_max_left _ _
  refine ⟨C', hc, fun N hN i => ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from Nat.zero_lt_one.trans_le hN)
  have hpow : 0 ≤ (N : ℝ)^(-D) := Real.rpow_nonneg hn.le _
  by_cases h : N₀ ≤ N
  · exact (measure_mono (hanti N i hc)).trans ((hlarge N h i).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hpow)))
  · have hh : (N : ℝ)^D ≤ (N₀ : ℝ)^D :=
      Real.rpow_le_rpow hn.le (by exact_mod_cast (not_le.mp h).le) hD.le
    have hh' : 1 ≤ C'*(N : ℝ)^(-D) := by
      calc 1 = (N : ℝ)^D*(N : ℝ)^(-D) := by
             rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hh.trans (le_max_right _ _)) hpow
    exact (measure_mono (subset_univ _)).trans ((hμ N i).trans (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hh'))

end CoulombCutoff
