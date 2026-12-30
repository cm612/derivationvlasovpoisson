module

public import RieszChaos.Setting.Measures

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped Topology

/-- Contiguity transfers convergence to zero of the expectations of uniformly
bounded observables whose second moments vanish under the reference laws. -/
theorem varSup_block_transfer (P Q : (n : ℕ) → Measure (Config n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hcont : ∀ A : (n : ℕ) → Set (Config n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => (Q n).real (A n)) atTop (𝓝 0) →
      Tendsto (fun n => (P n).real (A n)) atTop (𝓝 0))
    (g : (n : ℕ) → Config n → ℝ) (hm : ∀ n, Measurable (g n))
    (hb : ∀ n x, |g n x| ≤ 1)
    (hlim : Tendsto (fun n => ∫ x, (g n x)^2 ∂Q n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g n x ∂P n) atTop (𝓝 0) := by
  have hsq (n : ℕ) : Integrable (fun x => (g n x)^2) (Q n) := by
    refine (integrable_const (1 : ℝ)).mono' ((hm n).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb n x) 2
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let A (n : ℕ) : Set (Config n) := {x | ε^2 ≤ (g n x)^2}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le measurable_const ((hm n).pow_const 2)
  have hQ : Tendsto (fun n => (Q n).real (A n)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => (∫ x, (g n x)^2 ∂Q n) / ε^2)
      (fun n => measureReal_nonneg) (fun n => ?_) ?_
    · apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
      rw [mul_comm]
      exact mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => sq_nonneg (g n x)) (hsq n) (ε^2)
    · simpa only [zero_div] using hlim.div_const (ε^2)
  have hP := hcont A hA hQ
  filter_upwards [Metric.tendsto_nhds.mp hP ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  let I : Config n → ℝ := (A n).indicator (fun _ => 1)
  have hI : Integrable I (P n) := (integrable_const (1 : ℝ)).indicator (hA n)
  have hbound : ‖∫ x, g n x ∂P n‖ ≤ ε + (P n).real (A n) := calc
    _ ≤ ∫ x, ε + I x ∂P n := by
      apply norm_integral_le_of_norm_le ((integrable_const ε).add hI)
      refine Eventually.of_forall fun x => ?_
      change ‖g n x‖ ≤ ε + I x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ A n
      · rw [show I x = 1 from indicator_of_mem hx _]
        linarith [hb n x]
      · rw [show I x = 0 from indicator_of_notMem hx _, add_zero]
        have hs : (g n x)^2 < ε^2 := lt_of_not_ge hx
        by_contra! h
        exact (not_lt_of_ge (by
          rw [← sq_abs (g n x)]
          exact pow_le_pow_left₀ hε.le h.le 2)) hs
    _ = ε + (P n).real (A n) := by
      rw [integral_add (integrable_const ε) hI]
      simp [I, integral_indicator (hA n)]
  exact hbound.trans_lt (by dsimp [ε] at hn ⊢; linarith)

end RieszChaos.ProofsB
