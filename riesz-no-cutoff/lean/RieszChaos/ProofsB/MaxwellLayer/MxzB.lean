module

public import RieszChaos.ProofsB.MaxwellLayer.MxzA

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The bump equal to `1` on the ball of radius `2`, supported in the ball of radius `3`. -/
noncomputable def mxzBump : ContDiffBump (0 : ℝ) :=
  { rIn := 2, rOut := 3, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

theorem mxz_trunc : MxzTrunc := by
  let φ : ℝ → ℝ := mxzBump
  let Λ : ℝ → ℝ := fun x => x * φ x
  have hφc : ContDiff ℝ (⊤ : ℕ∞) φ := mxzBump.contDiff
  have hφ1 : ∀ x : ℝ, |x| < 2 → φ x = 1 := by
    intro x hx
    apply mxzBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hx.le.trans (le_of_eq rfl)
  have hφ01 : ∀ x : ℝ, |φ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg mxzBump.nonneg]
    exact mxzBump.le_one
  have hΛc : ContDiff ℝ (⊤ : ℕ∞) Λ := contDiff_id.mul hφc
  have hsupp : HasCompactSupport Λ :=
    mxzBump.hasCompactSupport.mul_left
  have hdsupp : HasCompactSupport (deriv Λ) := hsupp.deriv
  obtain ⟨C1, hC1⟩ := hΛc.continuous.bounded_above_of_compact_support hsupp
  obtain ⟨C2, hC2⟩ := (hΛc.continuous_deriv (by simp)).bounded_above_of_compact_support hdsupp
  refine ⟨Λ, hΛc.of_le (by simp), ?_, max (max C1 C2) 1, by positivity, ?_⟩
  · intro x hx
    have hev : Λ =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show |x| < 2 by linarith)] with y hy
      simp only [Λ, hφ1 y hy, mul_one]
    rw [hev.deriv_eq]
    simp
  · intro x
    have hΛx : |Λ x| ≤ |x| := by
      simp only [Λ, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg x) (hφ01 x)
    refine ⟨?_, ?_, ?_⟩
    · have h := hC1 x
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left C1 C2).trans (le_max_left _ 1))
    · exact hΛx.trans (le_mul_of_one_le_left (abs_nonneg x) (le_max_right _ 1))
    · have h := hC2 x
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right C1 C2).trans (le_max_left _ 1))

end RieszChaos.ProofsB.Mxw
