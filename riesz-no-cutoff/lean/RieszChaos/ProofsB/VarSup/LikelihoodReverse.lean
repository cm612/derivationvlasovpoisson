module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace RieszChaos.ProofsB

/-- An increasing multiple of a positive likelihood, capped at one, has expectation
arbitrarily close to one. -/
theorem varSup_likelihood_reverse {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ 1 - ε < ∫ z, min (K * Real.exp (-Y z)) 1 ∂μ := by
  let F (n : ℕ) (z : Ω) := min (((n : ℝ) + 1) * Real.exp (-Y z)) 1
  have hlim : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ _ : Ω, (1 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact ((aemeasurable_const.mul hY.neg.exp).min aemeasurable_const).aestronglyMeasurable
    · intro n
      apply ae_of_all
      intro z
      have hnonneg : 0 ≤ F n z := by dsimp [F]; positivity
      rw [Real.norm_of_nonneg hnonneg]
      exact min_le_right _ _
    · apply ae_of_all
      intro z
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_ge (1 / Real.exp (-Y z))
      filter_upwards [eventually_ge_atTop m] with n hn
      have hdiv : 1 / Real.exp (-Y z) ≤ (n : ℝ) + 1 :=
        hm.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
      exact (min_eq_right ((div_le_iff₀ (Real.exp_pos _)).mp hdiv)).symm
  have hlim' : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 1) := by
    simpa using hlim
  obtain ⟨n, hn⟩ := (hlim'.eventually (lt_mem_nhds (sub_lt_self 1 hε))).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

end RieszChaos.ProofsB
