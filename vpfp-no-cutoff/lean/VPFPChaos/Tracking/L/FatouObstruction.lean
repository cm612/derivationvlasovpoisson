module
public import VPFPChaos.Tracking.L.InitialForce

/-!
# Block L: why the initial-force step needs time-zero convergence

The time-zero reduction `trkL_trackSup_ge_initialForce` compares the difference quotient of
the reference velocity with `E 0 x`.  Its proof uses the limit
`E s (γ s) → E 0 x`.  This file records the elementary obstruction showing that boundedness
or continuity of `s ↦ E s (γ s)` on `(0, T]` alone does not imply any lower bound involving
`E 0 x`: the difference quotient can vanish identically while `E 0 x` is different.  In
particular, a Fatou/liminf argument on the time averages cannot replace the time-zero
input; one needs convergence (or at least Cesàro convergence) of the field along the
reference path.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **Obstruction to a Fatou/liminf-only initial-force proof.** There are `T > 0` and a
bounded function `E : ℝ → ℝ`, continuous on `(0, T]`, such that the average of `1 - E`
over `(0, t)` is identically zero for every `0 < t ≤ T`, while `1 - E 0 ≠ 0`.  Thus
boundedness (and even smoothness on `(0, T]`) of the field at positive times gives no
lower bound in terms of its value at time zero without a time-zero convergence input. -/
theorem trkL_initialForce_avg_counterexample :
    ∃ (T : ℝ) (E : ℝ → ℝ), 0 < T ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) T, |E s| ≤ 1) ∧
      ContinuousOn E (Set.Ioc (0 : ℝ) T) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) T,
        (t⁻¹) * ∫ s in (0 : ℝ)..t, ((1 : ℝ) - E s) = 0) ∧
      0 < |(1 : ℝ) - E 0| := by
  refine ⟨1, fun s => if s = 0 then 0 else 1, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hsne : s ≠ 0 := hs.1.ne'
    simp [hsne]
  · refine continuousOn_const (c := (1 : ℝ)).congr ?_
    intro s hs
    have hsne : s ≠ 0 := hs.1.ne'
    simp [hsne]
  · intro t ht
    have hint : ∫ s in (0 : ℝ)..t, ((1 : ℝ) - (fun s : ℝ => if s = 0 then 0 else 1) s)
        = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ht.1.le ?_
      intro s hs
      have hsne : s ≠ 0 := ne_of_gt hs.1
      simp [hsne]
    rw [hint]
    simp
  · simp

end VPFPChaos.Tracking
