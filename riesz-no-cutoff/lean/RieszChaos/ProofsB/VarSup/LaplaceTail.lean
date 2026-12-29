module

public import RieszChaos.Infra.SecondChaos

/-! # Truncating a sequence of likelihood ratios (TeX 184–194) -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

/-- A single superlinear moment bound prevents the exponential mean from
escaping to infinity when passing to bounded continuous tests. -/
theorem varSup_laplace_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (p C : ℝ) (hp : 1 < p)
    (h1 : ∀ n, Integrable (fun z => Real.exp (X n z)) μ)
    (h2 : ∀ n, Integrable (fun z => Real.exp (p * X n z)) μ)
    (hC : ∀ n, (∫ z, Real.exp (p * X n z) ∂μ) ≤ C)
    (hm : Tendsto (fun n => ∫ z, Real.exp (X n z) ∂μ) atTop (𝓝 1))
    (ht : ∀ K : ℝ, 0 < K →
      Tendsto (fun n => ∫ z, min (Real.exp (X n z)) K ∂μ) atTop
        (𝓝 (∫ z, min (Real.exp (Y z)) K ∂μ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ 1 - ε < ∫ z, min (Real.exp (Y z)) K ∂μ := by
  have he : Tendsto (fun t : ℝ => Real.exp ((1-p)*t)*C) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => (1-p)*t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hp)
    simpa only [zero_mul, Function.comp_def] using (Real.tendsto_exp_atBot.comp h).mul_const C
  obtain ⟨t,htε⟩ := (he.eventually (gt_mem_nhds hε)).exists
  let K := Real.exp t
  let c := Real.exp ((1-p)*t)
  have hK : 0 < K := Real.exp_pos _
  have hc : 0 < c := Real.exp_pos _
  refine ⟨K, hK, ?_⟩
  have h : 1 ≤ (∫ z, min (Real.exp (Y z)) K ∂μ) + c*C := by
    refine le_of_tendsto_of_tendsto hm ((ht K hK).add_const _) ?_
    refine Eventually.of_forall fun n => ?_
    have hmin : Integrable (fun z => min (Real.exp (X n z)) K) μ := (h1 n).inf (integrable_const K)
    calc
      _ ≤ ∫ z, min (Real.exp (X n z)) K + c * Real.exp (p * X n z) ∂μ := by
        refine integral_mono (h1 n) (hmin.add ((h2 n).const_mul c)) ?_
        intro z
        change Real.exp (X n z) ≤ min (Real.exp (X n z)) K + c * Real.exp (p * X n z)
        rcases le_total (Real.exp (X n z)) K with h|h
        · rw [min_eq_left h]
          exact le_add_of_nonneg_right (mul_nonneg hc.le (Real.exp_pos _).le)
        · rw [min_eq_right h]
          apply le_add_of_nonneg_of_le hK.le
          dsimp [c]
          rw [← Real.exp_add, Real.exp_le_exp]
          have htx : t ≤ X n z := Real.exp_le_exp.mp h
          nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr htx)]
      _ ≤ _ := by
        rw [integral_add hmin ((h2 n).const_mul c), integral_const_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hC n) hc.le) _
  change c * C < ε at htε
  linarith

end RieszChaos.ProofsB
