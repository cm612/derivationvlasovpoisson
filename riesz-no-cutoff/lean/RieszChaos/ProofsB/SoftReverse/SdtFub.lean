module

public import RieszChaos.ProofsB.SoftReverse.SdtTimeK
public import RieszChaos.ProofsB.SoftReverse.SdtMeas

/-! # Fubini for time integrals and the product kernel bound (prefix `sdt_`)

`∫ z' (∫_{a₁}^{b₁} F₁(u,z'))(∫_{a₂}^{b₂} F₂(v,z')) dμ ≤ ∫_{I₁×I₂} K`, and the bound of `∫_{I₁×I₂} c (d+|u-v|)^{-α}`. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
open RieszChaos

namespace RieszChaos.ProofsB

/-- Fubini and the pointwise pair bound for two time integrals. -/
lemma sdt_fubini {μ : Measure Phase} [IsProbabilityMeasure μ] {F1 F2 : ℝ → Phase → ℝ}
    (hF1 : Continuous (fun q : ℝ × Phase => F1 q.1 q.2))
    (hF2 : Continuous (fun q : ℝ × Phase => F2 q.1 q.2))
    {B1 B2 : ℝ} (hB1 : ∀ u z, |F1 u z| ≤ B1) (hB2 : ∀ u z, |F2 u z| ≤ B2)
    {a1 b1 a2 b2 : ℝ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2)
    {K : ℝ × ℝ → ℝ} (hK : Continuous K) {BK : ℝ} (hK0 : ∀ p, 0 ≤ K p) (hKB : ∀ p, K p ≤ BK)
    (hpair : ∀ u ∈ Icc a1 b1, ∀ v ∈ Icc a2 b2, ∫ z, F1 u z * F2 v z ∂μ ≤ K (u, v)) :
    ∫ z, (∫ u in a1..b1, F1 u z) * (∫ v in a2..b2, F2 v z) ∂μ ≤
      ∫ p, K p ∂((volume.restrict (Ioc a1 b1)).prod (volume.restrict (Ioc a2 b2))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a1 b1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc a2 b2)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  set P := (volume.restrict (Ioc a1 b1)).prod (volume.restrict (Ioc a2 b2)) with hPdef
  have hA : ∀ z, (∫ u in a1..b1, F1 u z) * (∫ v in a2..b2, F2 v z) =
      ∫ p, F1 p.1 z * F2 p.2 z ∂P := by
    intro z
    rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2]
    exact (integral_prod_mul (fun u => F1 u z) (fun v => F2 v z)).symm
  have hint : Integrable (Function.uncurry (fun (z : Phase) (p : ℝ × ℝ) => F1 p.1 z * F2 p.2 z))
      (μ.prod P) := by
    refine Integrable.mono' (integrable_const (B1 * B2)) ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have c1 : Continuous (fun q : Phase × (ℝ × ℝ) => F1 q.2.1 q.1) :=
        hF1.comp (by fun_prop : Continuous (fun q : Phase × (ℝ × ℝ) => (q.2.1, q.1)))
      have c2 : Continuous (fun q : Phase × (ℝ × ℝ) => F2 q.2.2 q.1) :=
        hF2.comp (by fun_prop : Continuous (fun q : Phase × (ℝ × ℝ) => (q.2.2, q.1)))
      exact c1.mul c2
    · refine Filter.Eventually.of_forall (fun q => ?_)
      show ‖F1 q.2.1 q.1 * F2 q.2.2 q.1‖ ≤ B1 * B2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB1 _ _) (hB2 _ _) (abs_nonneg _) (le_trans (abs_nonneg (F1 q.2.1 q.1)) (hB1 q.2.1 q.1))
  have hswap : ∫ z, ∫ p, F1 p.1 z * F2 p.2 z ∂P ∂μ = ∫ p, ∫ z, F1 p.1 z * F2 p.2 z ∂μ ∂P :=
    integral_integral_swap hint
  have hmeas : StronglyMeasurable (fun q : (ℝ × ℝ) × Phase => F1 q.1.1 q.2 * F2 q.1.2 q.2) := by
    apply Continuous.stronglyMeasurable
    have c1 : Continuous (fun q : (ℝ × ℝ) × Phase => F1 q.1.1 q.2) :=
      hF1.comp (by fun_prop : Continuous (fun q : (ℝ × ℝ) × Phase => (q.1.1, q.2)))
    have c2 : Continuous (fun q : (ℝ × ℝ) × Phase => F2 q.1.2 q.2) :=
      hF2.comp (by fun_prop : Continuous (fun q : (ℝ × ℝ) × Phase => (q.1.2, q.2)))
    exact c1.mul c2
  have hG : StronglyMeasurable (fun p : ℝ × ℝ => ∫ z, F1 p.1 z * F2 p.2 z ∂μ) :=
    hmeas.integral_prod_right'
  have hGb : ∀ p : ℝ × ℝ, ‖∫ z, F1 p.1 z * F2 p.2 z ∂μ‖ ≤ B1 * B2 := by
    intro p
    have hb : ∀ z, ‖F1 p.1 z * F2 p.2 z‖ ≤ B1 * B2 := by
      intro z
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB1 _ _) (hB2 _ _) (abs_nonneg _) (le_trans (abs_nonneg (F1 p.1 z)) (hB1 p.1 z))
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => F1 p.1 z * F2 p.2 z)
      (Filter.Eventually.of_forall hb)
    simpa using this
  have hGint : Integrable (fun p : ℝ × ℝ => ∫ z, F1 p.1 z * F2 p.2 z ∂μ) P :=
    Integrable.mono' (integrable_const (B1 * B2)) hG.aestronglyMeasurable
      (Filter.Eventually.of_forall hGb)
  have hKint : Integrable K P := by
    refine Integrable.mono' (integrable_const (max BK 0)) hK.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hK0 p)]
    exact le_max_of_le_left (hKB p)
  have hae : ∀ᵐ p ∂P, p ∈ Ioc a1 b1 ×ˢ Ioc a2 b2 := by
    have hP : P = (volume : Measure (ℝ × ℝ)).restrict (Ioc a1 b1 ×ˢ Ioc a2 b2) := by
      rw [hPdef, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hP]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  calc ∫ z, (∫ u in a1..b1, F1 u z) * (∫ v in a2..b2, F2 v z) ∂μ
      = ∫ z, ∫ p, F1 p.1 z * F2 p.2 z ∂P ∂μ := integral_congr_ae (Filter.Eventually.of_forall hA)
    _ = ∫ p, ∫ z, F1 p.1 z * F2 p.2 z ∂μ ∂P := hswap
    _ ≤ ∫ p, K p ∂P := by
      apply integral_mono_ae hGint hKint
      filter_upwards [hae] with p hp
      exact hpair p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)

end RieszChaos.ProofsB
