module

public import RieszChaos.ProofsB.SoftReverse.SofFdd
public import RieszChaos.ProofsB.Lead.PthFdd
public import RieszChaos.Soft.Trajectory

/-! # Path-level lemmas for `sof_process_limit` (part 1)

Bounds, integrability, continuity and measurability of the pair averages and of the
exact log-likelihood paths, and the algebraic decomposition
`Λ = PKA + a + R` of the exact paths. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

/-- The pair average of a bounded kernel is bounded by `N K`. -/
lemma sof_pka_abs_le {N : ℕ} (P : Phase → Phase → ℝ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y, |P x y| ≤ K) (Z : Config N) : |pairKernelAverage P Z| ≤ N * K := by
  have hsum : |∑ i : Fin N, ∑ j : Fin N, if i < j then P (Z i) (Z j) else 0|
      ≤ N * N * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |∑ j : Fin N, if i < j then P (Z i) (Z j) else 0|
        ≤ ∑ i : Fin N, ∑ j : Fin N, K := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          split_ifs
          · exact hK _ _
          · simpa using hK0
      _ = N * N * K := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  unfold pairKernelAverage
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹)]
  calc (N:ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N, if i < j then P (Z i) (Z j) else 0|
      ≤ (N:ℝ)⁻¹ * (N * N * K) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ N * K := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · subst h0
        simp
      · have hN : (N:ℝ) ≠ 0 := by positivity
        field_simp
        exact le_rfl

/-- The pair average is the finite sum of the kernel values, so it is continuous in a
parameter as soon as the kernel is. -/
lemma sof_pka_contOn {N : ℕ} {s : Set ℝ} {A : ℝ → Phase → Phase → ℝ}
    (hA : ∀ z w, ContinuousOn (fun t => A t z w) s) (Z : Config N) :
    ContinuousOn (fun t => pairKernelAverage (A t) Z) s := by
  unfold pairKernelAverage
  refine ContinuousOn.mul continuousOn_const ?_
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [if_pos h]
    exact continuousOn_iff_continuous_restrict.mp (hA _ _)
  · simp only [if_neg h]
    exact continuous_const

/-- Fourth powers of differences of two pair averages are integrable for a bounded kernel. -/
lemma sof_pka_diff_pow4_integrable {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    {P Q : Phase → Phase → ℝ} (hP : Measurable (Function.uncurry P))
    (hQ : Measurable (Function.uncurry Q)) {K : ℝ} (hK0 : 0 ≤ K)
    (hPK : ∀ x y, |P x y| ≤ K) (hQK : ∀ x y, |Q x y| ≤ K) :
    Integrable (fun Z : Config N => (pairKernelAverage P Z - pairKernelAverage Q Z) ^ 4) μ := by
  have hm : Measurable (fun Z : Config N => (pairKernelAverage P Z - pairKernelAverage Q Z) ^ 4) :=
    ((pth_pka_meas hP).sub (pth_pka_meas hQ)).pow_const 4
  refine Integrable.of_bound hm.aestronglyMeasurable ((2 * N * K) ^ 4) (ae_of_all _ fun Z => ?_)
  have hP' := sof_pka_abs_le P hK0 hPK Z
  have hQ' := sof_pka_abs_le Q hK0 hQK Z
  have hd : |pairKernelAverage P Z - pairKernelAverage Q Z| ≤ 2 * N * K := by
    refine (abs_sub _ _).trans ?_
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h4 : (pairKernelAverage P Z - pairKernelAverage Q Z) ^ 4
      = |pairKernelAverage P Z - pairKernelAverage Q Z| ^ 4 := by
    rw [pow_abs, abs_of_nonneg (by positivity)]
  rw [h4]
  exact pow_le_pow_left₀ (abs_nonneg _) hd 4

/-- For a fixed `t` in an interval where `log f` is jointly `C¹`, the map
`z ↦ log f t z` is continuous. -/
lemma sof_log_cont {T0 : ℝ} {g : ℝ → Phase → ℝ} {t : ℝ}
    (hcd : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Real.log (g p.1 p.2))
      ((softTimeInterval T0) ×ˢ (Set.univ : Set Phase)))
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => Real.log (g t z)) := by
  have hc : Continuous (fun z : Phase => (t, z)) := by fun_prop
  exact hcd.continuousOn.comp_continuous hc (fun z => ⟨ht, Set.mem_univ z⟩)

/-- Measurability in the configuration of the exact log-likelihood at a fixed time. -/
lemma sof_pathLogRatio_meas {N : ℕ} {S : ℝ → Config N → Config N} {fd : ℝ → Phase → ℝ}
    {fin : Phase → ℝ} {T0 : ℝ}
    (hS : ∀ t, Measurable (S t))
    (hfin : Continuous (fun z : Phase => Real.log (fin z)))
    (hfd : ∀ t ∈ softTimeInterval T0, Continuous (fun z : Phase => Real.log (fd t z)))
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N => pathLogRatio S fd fin t Z) := by
  unfold pathLogRatio
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.sub ?_ ?_
  · exact hfin.measurable.comp (measurable_pi_apply i)
  · exact (hfd t ht).measurable.comp ((measurable_pi_apply i).comp (hS t))

/-- The exact scaled likelihood decomposes into pair average, mean and remainder. -/
lemma sof_scaled_decomp {σ : ℝ} {β : ℝ → ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    {fd : ℝ → Phase → ℝ} {fin : Phase → ℝ} {A : ℝ → Phase → Phase → ℝ} {a : ℝ → ℝ}
    (t : ℝ) (Z : Config N) :
    softScaledLikelihoodAt σ β S fd fin t Z
      = pairKernelAverage (A t) Z / Real.sqrt (softLogScale σ N)
        + (a t - softLogScale σ N * β t) / Real.sqrt (softLogScale σ N)
        + (pathLogRatio S fd fin t Z - pairKernelAverage (A t) Z - a t)
          / Real.sqrt (softLogScale σ N) := by
  unfold softScaledLikelihoodAt
  ring

/-- The exact initial-layer likelihood decomposes into pair average, mean and remainder. -/
lemma sof_layer_decomp {σ : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
    {fd : ℝ → Phase → ℝ} {fin : Phase → ℝ} {A : ℝ → Phase → Phase → ℝ} {a : ℝ → ℝ} (u : ℝ)
    (Z : Config N) :
    softInitialLayerLikelihoodAt σ S fd fin u Z
      = pairKernelAverage (A (u / softLogScale σ N)) Z + a (u / softLogScale σ N)
        + (pathLogRatio S fd fin (u / softLogScale σ N) Z
          - pairKernelAverage (A (u / softLogScale σ N)) Z - a (u / softLogScale σ N)) := by
  unfold softInitialLayerLikelihoodAt
  ring

end RieszChaos.ProofsB
