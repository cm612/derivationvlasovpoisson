module

public import RieszChaos.ProofsB.ZeroSub.Zsp6B1

/-! # zsp_6, part B2: measurability and pointwise bounds of the linearised kernels, for a general
density `g` (applied to `F N`). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Measurability of the spatial density of a continuous phase density. -/
theorem zsp6_density_meas {g : ℝ → Phase → ℝ} {t : ℝ} (hc : Continuous (g t)) :
    Measurable (spatialDensity g t) := by
  unfold spatialDensity
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
    (f := fun z : Pos × Pos => g t z) hc.stronglyMeasurable).measurable

/-- Measurability of the regularised Riesz field, given a measurable spatial density. -/
theorem zsp6_regField_meas {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {g : ℝ → Phase → ℝ} {t : ℝ} (hρ : Measurable (spatialDensity g t)) :
    Measurable (fun x : Pos => regularisedRieszField α χ R g t x) := by
  have hK := pr_regKernel_measurable (α := α) hχ hR
  have hf : Measurable (fun p : Pos × Pos => spatialDensity g t p.2 • regularisedKernel α χ R (p.1 - p.2)) :=
    (hρ.comp measurable_snd).smul (hK.comp (measurable_fst.sub measurable_snd))
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))
    (f := fun p : Pos × Pos => spatialDensity g t p.2 • regularisedKernel α χ R (p.1 - p.2))
    hf.stronglyMeasurable).measurable

/-- A nonnegative integrable density with a uniform bound `M` controls the regularised field
uniformly in the evaluation point. -/
theorem zsp6_regField_bound {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (hα0 : 0 < α) (hα3 : α < 3) {ρ : Pos → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρint : Integrable ρ)
    {M : ℝ} (hM0 : 0 ≤ M) (hρM : ∀ y, ρ y ≤ M) :
    ∃ Cr : ℝ, ∀ x : Pos, ‖∫ y : Pos, ρ y • regularisedKernel α χ R (x - y)‖ ≤ Cr := by
  obtain ⟨C, _, hball⟩ := RieszChaos.N2.integral_ball_rieszKernel_norm_le (α := α) hα0 hα3
  refine ⟨M * C + ∫ y, ρ y, fun x => ?_⟩
  set G : Pos → ℝ := fun y => (Metric.ball x 1).indicator (fun y => M * ‖rieszKernel α (x - y)‖) y
    + ρ y with hG
  have hmeas : MeasurableSet (Metric.ball x (1:ℝ)) := measurableSet_ball
  have hIind : Integrable ((Metric.ball x 1).indicator (fun y : Pos => M * ‖rieszKernel α (x - y)‖))
      (volume : Measure Pos) :=
    (integrable_indicator_iff hmeas).2 ((hball x).1.const_mul M)
  have hGint : Integrable G (volume : Measure Pos) := hIind.add hρint
  have hpt : ∀ y, ‖ρ y • regularisedKernel α χ R (x - y)‖ ≤ G y := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg (hρ0 y)]
    show ρ y * _ ≤ (Metric.ball x 1).indicator (fun y => M * ‖rieszKernel α (x - y)‖) y + ρ y
    by_cases hy : y ∈ Metric.ball x 1
    · rw [Set.indicator_of_mem hy]
      have h1 := zsp6_regKernel_norm_le (α := α) hχ hR (x - y)
      have h2 : ρ y * ‖regularisedKernel α χ R (x - y)‖ ≤ M * ‖rieszKernel α (x - y)‖ :=
        mul_le_mul (hρM y) h1 (norm_nonneg _) hM0
      linarith [hρ0 y]
    · rw [Set.indicator_of_notMem hy]
      have hn : 1 ≤ ‖x - y‖ := by
        rw [Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
        exact hy
      have h1 := zsp6_regKernel_norm_le (α := α) hχ hR (x - y)
      have h2 := zsp6_rieszKernel_le_one hα0 hn
      have h3 : ‖regularisedKernel α χ R (x - y)‖ ≤ 1 := h1.trans h2
      have h4 : ρ y * ‖regularisedKernel α χ R (x - y)‖ ≤ ρ y * 1 :=
        mul_le_mul_of_nonneg_left h3 (hρ0 y)
      rw [zero_add]
      linarith
  have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure Pos))
    (fun y : Pos => ρ y • regularisedKernel α χ R (x - y))
  refine hnorm.trans ?_
  calc ∫ y, ‖ρ y • regularisedKernel α χ R (x - y)‖ ∂(volume : Measure Pos)
      ≤ ∫ y, G y ∂(volume : Measure Pos) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _) hGint
          (Filter.Eventually.of_forall hpt)
    _ = (∫ y, (Metric.ball x 1).indicator (fun y : Pos => M * ‖rieszKernel α (x - y)‖) y
          ∂(volume : Measure Pos)) + ∫ y, ρ y ∂(volume : Measure Pos) :=
        integral_add hIind hρint
    _ ≤ M * C + ∫ y, ρ y ∂(volume : Measure Pos) := by
        gcongr
        rw [integral_indicator hmeas, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hball x).2 hM0

/-- Pointwise bound of the linearised kernel by the score and the Riesz kernel. -/
theorem zsp6_lin_norm_le {α : ℝ} {g : ℝ → Phase → ℝ} {t : ℝ} {Cs Ce lam : ℝ}
    (hsc : ∀ z : Phase, ‖velocityScore g t z‖ ≤ Cs * g t z ^ (-lam))
    (hE : ∀ x : Pos, ‖rieszField α g t x‖ ≤ Ce) (hCs : 0 ≤ Cs) (hg0 : ∀ z, 0 ≤ g t z)
    (u z' : Phase) :
    ‖linearisedKernel α g t u z'‖ ≤
      Cs * g t u ^ (-lam) * (‖rieszKernel α (position u - position z')‖ + Ce) := by
  unfold linearisedKernel linearisedForceKernel
  have hi := norm_inner_le_norm (𝕜 := ℝ) (velocityScore g t u)
    (rieszKernel α (position u - position z') - rieszField α g t (position u))
  have hn : ‖rieszKernel α (position u - position z') - rieszField α g t (position u)‖ ≤
      ‖rieszKernel α (position u - position z')‖ + Ce :=
    (norm_sub_le _ _).trans (by linarith [hE (position u)])
  have hs0 : 0 ≤ ‖velocityScore g t u‖ := norm_nonneg _
  calc ‖inner ℝ (velocityScore g t u) (rieszKernel α (position u - position z') -
        rieszField α g t (position u))‖
      ≤ ‖velocityScore g t u‖ * ‖rieszKernel α (position u - position z') -
          rieszField α g t (position u)‖ := hi
    _ ≤ Cs * g t u ^ (-lam) * (‖rieszKernel α (position u - position z')‖ + Ce) :=
        mul_le_mul (hsc u) hn (norm_nonneg _) (mul_nonneg hCs (Real.rpow_nonneg (hg0 u) _))

end RieszChaos.ProofsB
