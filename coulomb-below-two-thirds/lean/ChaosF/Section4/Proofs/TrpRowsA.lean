module
public import RepulsiveChaos.Infra.Product

/-! # `triple_sum_test`: abstract row bounds for a symmetric kernel (helper prefix `trp_`)

For a symmetric kernel `0 ≤ V ≤ w` with mean at most `m` the Gram kernel `N ∫ V(z,u) V(z',u) dμ(u)`
is at most `N w m` and has mean at most `N m²` in the second variable. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped ENNReal

theorem trp_int_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

theorem trp_gram_fubini {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (V : α → α → ℝ) (hVm : Measurable (Function.uncurry V)) (w : ℝ)
    (hV0 : ∀ z z', 0 ≤ V z z') (hVw : ∀ z z', V z z' ≤ w) (z : α) :
    ∫ z', ∫ u, V z u * V z' u ∂μ ∂μ = ∫ u, V z u * ∫ z', V z' u ∂μ ∂μ := by
  have hw : 0 ≤ w := (hV0 z z).trans (hVw z z)
  have hmeas : Measurable (fun p : α × α => V z p.2 * V p.1 p.2) := by
    have h1 : Measurable (fun p : α × α => V z p.2) :=
      hVm.comp (measurable_const.prodMk measurable_snd)
    exact h1.mul hVm
  have hint : Integrable (fun p : α × α => V z p.2 * V p.1 p.2) (μ.prod μ) := by
    refine trp_int_bdd hmeas (C := w * w) fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 _ _) (hV0 _ _))]
    exact mul_le_mul (hVw _ _) (hVw _ _) (hV0 _ _) hw
  rw [integral_integral_swap hint]
  congr 1
  funext u
  rw [integral_const_mul]

theorem trp_gram_props {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (V : α → α → ℝ) (hVm : Measurable (Function.uncurry V)) (w m N : ℝ)
    (hV0 : ∀ z z', 0 ≤ V z z') (hVw : ∀ z z', V z z' ≤ w) (hVs : ∀ z z', V z z' = V z' z)
    (hVm' : ∀ z, ∫ z', V z z' ∂μ ≤ m) (hN : 0 ≤ N) (hw : 0 ≤ w) (hm : 0 ≤ m) :
    Measurable (Function.uncurry fun z z' => N * ∫ u, V z u * V z' u ∂μ) ∧
    (∀ z z', 0 ≤ N * ∫ u, V z u * V z' u ∂μ) ∧
    (∀ z z', N * ∫ u, V z u * V z' u ∂μ ≤ N * (w * m)) ∧
    (∀ z, ∫ z', N * ∫ u, V z u * V z' u ∂μ ∂μ ≤ N * (m * m)) := by
  have hVm2 : Measurable (fun u : α => ∫ z', V z' u ∂μ) := by
    have F : Measurable (fun q : α × α => V q.2 q.1) := hVm.comp (measurable_snd.prodMk measurable_fst)
    exact (F.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hF : Measurable (fun q : (α × α) × α => V q.1.1 q.2 * V q.1.2 q.2) := by
    have h1 : Measurable (fun q : (α × α) × α => V q.1.1 q.2) :=
      hVm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun q : (α × α) × α => V q.1.2 q.2) :=
      hVm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact h1.mul h2
  have hGm : Measurable (fun p : α × α => ∫ u, V p.1 u * V p.2 u ∂μ) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  refine ⟨?_, fun z z' => mul_nonneg hN (integral_nonneg fun u => mul_nonneg (hV0 _ _) (hV0 _ _)),
    fun z z' => ?_, fun z => ?_⟩
  · exact (hGm.const_mul N)
  · apply mul_le_mul_of_nonneg_left _ hN
    have hint1 : Integrable (fun u => V z u * V z' u) μ :=
      trp_int_bdd ((hVm.comp (measurable_const.prodMk measurable_id)).mul
        (hVm.comp (measurable_const.prodMk measurable_id))) (C := w * w) fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 _ _) (hV0 _ _))]
        exact mul_le_mul (hVw _ _) (hVw _ _) (hV0 _ _) hw
    have hint2 : Integrable (fun u => w * V z' u) μ :=
      trp_int_bdd (measurable_const.mul (hVm.comp (measurable_const.prodMk measurable_id)))
        (C := w * w) fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (hV0 _ _))]
        exact mul_le_mul_of_nonneg_left (hVw _ _) hw
    calc ∫ u, V z u * V z' u ∂μ ≤ ∫ u, w * V z' u ∂μ :=
          integral_mono hint1 hint2 fun u => mul_le_mul_of_nonneg_right (hVw _ _) (hV0 _ _)
      _ = w * ∫ u, V z' u ∂μ := integral_const_mul _ _
      _ ≤ w * m := mul_le_mul_of_nonneg_left (hVm' z') hw
  · rw [integral_const_mul, trp_gram_fubini μ V hVm w hV0 hVw z]
    apply mul_le_mul_of_nonneg_left _ hN
    have hsw : ∀ u, ∫ z', V z' u ∂μ ≤ m := fun u => by
      have : (fun z' => V z' u) = fun z' => V u z' := funext fun z' => hVs z' u
      rw [this]; exact hVm' u
    have hVmeas : Measurable (fun u => V z u) := hVm.comp (measurable_const.prodMk measurable_id)
    have hint1 : Integrable (fun u => V z u * ∫ z', V z' u ∂μ) μ :=
      trp_int_bdd (hVmeas.mul hVm2) (C := w * w) fun u => by
        have hb : ‖∫ z', V z' u ∂μ‖ ≤ w := by
          have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun z' => V z' u) (C := w)
            (ae_of_all _ fun z' => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hV0 z' u)]; exact hVw z' u)
          have hI0 : 0 ≤ ∫ z', V z' u ∂μ := integral_nonneg fun z' => hV0 z' u
          simpa [Real.norm_eq_abs, abs_of_nonneg hI0] using this
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 _ _)]
        exact mul_le_mul (hVw _ _) (by simpa [Real.norm_eq_abs] using hb) (abs_nonneg _) hw
    have hint2 : Integrable (fun u => V z u * m) μ :=
      trp_int_bdd (hVmeas.mul measurable_const) (C := w * |m|) fun u => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV0 _ _)]
        exact mul_le_mul_of_nonneg_right (hVw _ _) (abs_nonneg _)
    calc ∫ u, V z u * ∫ z', V z' u ∂μ ∂μ ≤ ∫ u, V z u * m ∂μ :=
          integral_mono hint1 hint2 fun u => mul_le_mul_of_nonneg_left (hsw u) (hV0 _ _)
      _ = (∫ u, V z u ∂μ) * m := integral_mul_const _ _
      _ ≤ m * m := mul_le_mul_of_nonneg_right (hVm' z) hm

end ChaosF.Proofs
