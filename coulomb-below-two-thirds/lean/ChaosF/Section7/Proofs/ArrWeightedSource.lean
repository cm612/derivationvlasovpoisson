module

public import ChaosF.Setting.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Time-integrated sources and their centered versions -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

noncomputable def arr_weighted_ui {α : Type} (g : ℝ → α → Pos) (a b : ℝ) (z : α) : Pos :=
  ∫ u in a..b, g u z

section

variable {α : Type} [MeasurableSpace α] (g : ℝ → α → Pos) {a b M : ℝ}

theorem arr_weighted_ui_meas (hg : Measurable (Function.uncurry g)) (hab : a ≤ b) :
    Measurable (arr_weighted_ui g a b) := by
  have hswap : Measurable (Function.uncurry fun (z : α) (u : ℝ) => g u z) :=
    hg.comp measurable_swap
  have hmeas := (hswap.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioc a b))).measurable
  change Measurable (fun z => ∫ u in a..b, g u z)
  simp_rw [intervalIntegral.integral_of_le hab]
  exact hmeas

omit [MeasurableSpace α] in
theorem arr_weighted_ui_bound (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖g t z‖ ≤ M) (z : α) :
    ‖arr_weighted_ui g a b z‖ ≤ (b-a)*M := by
  have hbd : ∀ t ∈ uIoc a b, ‖g t z‖ ≤ M := by
    rw [uIoc_of_le hab]
    exact fun t ht => hb t ⟨ht.1.le, ht.2⟩ z
  simpa only [arr_weighted_ui, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd

theorem arr_weighted_ui_mem (μ : Measure α) [IsProbabilityMeasure μ]
    (hg : Measurable (Function.uncurry g)) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖g t z‖ ≤ M) :
    MemLp (arr_weighted_ui g a b) 2 μ :=
  MemLp.of_bound (arr_weighted_ui_meas g hg hab).aestronglyMeasurable _
    (Filter.Eventually.of_forall (arr_weighted_ui_bound g hab hb))

theorem arr_weighted_ui_integrable (hg : Measurable (Function.uncurry g)) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖g t z‖ ≤ M) (z : α) :
    IntervalIntegrable (fun u => g u z) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hm : Measurable (fun u => g u z) := hg.comp (measurable_id.prodMk measurable_const)
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hb t ⟨ht.1.le, ht.2⟩ z)

variable (μ : Measure α) [IsProbabilityMeasure μ]

private theorem arr_weighted_ui_product (hg : Measurable (Function.uncurry g))
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖g t z‖ ≤ M) :
    Integrable (Function.uncurry g) ((volume.restrict (Ioc a b)).prod μ) := by
  refine Integrable.of_bound hg.aestronglyMeasurable M ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hg.norm measurable_const)).mpr
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
    Filter.Eventually.of_forall (hb t ⟨ht.1.le, ht.2⟩)

theorem arr_weighted_ui_center_integrable (hg : Measurable (Function.uncurry g)) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖g t z‖ ≤ M) (z : α) :
    IntervalIntegrable (fun u => g u z - ∫ x, g u x ∂μ) volume a b := by
  have hmean : IntervalIntegrable (fun u => ∫ x, g u x ∂μ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (arr_weighted_ui_product g μ hg hb).integral_prod_left
  exact (arr_weighted_ui_integrable g hg hab hb z).sub hmean

theorem arr_weighted_ui_center (hg : Measurable (Function.uncurry g)) (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, ∀ z, ‖g t z‖ ≤ M) (z : α) :
    (∫ u in a..b, (g u z - ∫ x, g u x ∂μ)) =
      arr_weighted_ui g a b z - ∫ x, arr_weighted_ui g a b x ∂μ := by
  have hprod := arr_weighted_ui_product g μ hg hb
  have hmean : IntervalIntegrable (fun u => ∫ x, g u x ∂μ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hprod.integral_prod_left
  have hswap := intervalIntegral_integral_swap (a := a) (b := b) (f := g)
    (by simpa only [uIoc_of_le hab] using hprod)
  have hsub := intervalIntegral.integral_sub (arr_weighted_ui_integrable g hg hab hb z) hmean
  rw [hsub, hswap]
  rfl

end

end ChaosF.Proofs
