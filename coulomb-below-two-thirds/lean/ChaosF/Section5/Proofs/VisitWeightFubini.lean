module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter
open scoped ENNReal

lemma visit_restrict_finite (a b : ℝ) : IsFiniteMeasure (volume.restrict (Icc a b)) := by
  exact ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact isCompact_Icc.measure_lt_top⟩

lemma visit_integrable_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ z, 0 ≤ g z ∧ g z ≤ B) :
    Integrable g μ := by
  refine (integrable_const (μ:=μ) (c:=B)).mono' hg.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hB z).1]; exact (hB z).2

/-- Bounded nonnegative joint integrand on a finite time interval:
a uniform mark-law mean at each time gives the same bound after time
integration, multiplied by the interval length. -/
theorem visit_fubini_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : ℝ) (hab : a ≤ b) (g : Ω → ℝ → ℝ)
    (hg : Measurable (Function.uncurry g))
    (hbound : ∀ z u, 0 ≤ g z u ∧ g z u ≤ 2)
    (m : ℝ) (hm : ∀ u, ∫ z,g z u ∂μ ≤ m) :
    Integrable (fun z => ∫ u in Icc a b,g z u) μ ∧
      (∫ z,(∫ u in Icc a b,g z u) ∂μ) ≤ (b-a)*m := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  letI : IsFiniteMeasure ν := visit_restrict_finite a b
  have hgp : Integrable (Function.uncurry g) (μ.prod ν) :=
    visit_integrable_bounded _ _ hg _ (fun p=>hbound p.1 p.2)
  have hInt := hgp.integral_prod_left
  have hInt' := hgp.integral_prod_right
  refine ⟨hInt,?_⟩
  change (∫ z,∫ u,g z u ∂ν ∂μ) ≤ _
  rw [integral_integral_swap hgp]
  calc
    _ ≤ ∫ _,m ∂ν := integral_mono hInt' (integrable_const _) hm
    _ = _ := by
      rw [integral_const,smul_eq_mul]
      change (volume.restrict (Icc a b)).real univ*m = _
      rw [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

end ChaosF.Proofs
