module

public import RieszChaos.ProofsB.SoftReverse.RvsSamSplit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- A bounded measurable function is integrable on a finite measure. -/
lemma rvs_int_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

/-- Block integral identity: `∫ ind(first k) · G = ∫_a ind(a) ∫_b G(a,b)` for the product law. -/
lemma rvs_split_int (k l : ℕ) (P : Measure X) [IsProbabilityMeasure P]
    (ind : (Fin k → X) → ℝ) (hind : Measurable ind) {Ci : ℝ} (hCi : ∀ a, |ind a| ≤ Ci)
    (G : (Fin (k + l) → X) → ℝ) (hG : Measurable G) {C : ℝ} (hC : ∀ x, |G x| ≤ C) :
    ∫ x, ind (fun i : Fin k => x (Fin.castAdd l i)) * G x ∂(Measure.pi fun _ : Fin (k + l) => P)
      = ∫ a, ind a * (∫ b, G (Fin.append a b) ∂(Measure.pi fun _ : Fin l => P))
          ∂(Measure.pi fun _ : Fin k => P) := by
  rw [← rvsAppend_map k l P, integral_map rvsAppend_measurable.aemeasurable]
  · have hint : ∀ z : (Fin k → X) × (Fin l → X),
        ind (fun i : Fin k => rvsAppend z (Fin.castAdd l i)) * G (rvsAppend z)
          = ind z.1 * G (rvsAppend z) := by
      intro z
      have : (fun i : Fin k => rvsAppend z (Fin.castAdd l i)) = z.1 :=
        rvsAppend_restrict z.1 z.2
      rw [this]
    simp only [hint]
    have hint' : Integrable (fun z : (Fin k → X) × (Fin l → X) => ind z.1 * G (rvsAppend z))
        ((Measure.pi fun _ : Fin k => P).prod (Measure.pi fun _ : Fin l => P)) := by
      refine rvs_int_bdd _ ((hind.comp measurable_fst).mul (hG.comp rvsAppend_measurable)) (C := Ci * C) ?_
      intro z
      rw [abs_mul]
      exact mul_le_mul (hCi _) (hC _) (abs_nonneg _) (le_trans (abs_nonneg _) (hCi z.1))
    rw [integral_prod _ hint']
    simp only [rvsAppend, integral_const_mul]
  · have hr : Measurable (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    exact ((hind.comp hr).mul hG).aestronglyMeasurable

/-- Conditional expectation given the first `k` marks of a bounded measurable function
of `k + l` marks under the product law: `E[F | first k] = ∫ F(a, b) dP^l(b)` a.e. -/
theorem rvs_sam_condExp (k l : ℕ) (P : Measure X) [IsProbabilityMeasure P]
    (F : (Fin (k + l) → X) → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    condExp (MeasurableSpace.comap (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i))
        inferInstance) (Measure.pi fun _ : Fin (k + l) => P) F
      =ᵐ[Measure.pi fun _ : Fin (k + l) => P]
        fun x => ∫ b, F (Fin.append (fun i : Fin k => x (Fin.castAdd l i)) b)
          ∂(Measure.pi fun _ : Fin l => P) := by
  have hr : Measurable (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hjoint : Measurable (fun z : (Fin k → X) × (Fin l → X) => F (rvsAppend z)) :=
    hF.comp rvsAppend_measurable
  have hfb_meas : Measurable (fun a : Fin k → X =>
      ∫ b, F (Fin.append a b) ∂(Measure.pi fun _ : Fin l => P)) :=
    (hjoint.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin l => P)).measurable
  have hfb_bd : ∀ a : Fin k → X,
      |∫ b, F (Fin.append a b) ∂(Measure.pi fun _ : Fin l => P)| ≤ C := by
    intro a
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin l => P) (C := C)
      (f := fun b => F (Fin.append a b))
      (ae_of_all _ fun b => by simpa [Real.norm_eq_abs] using hC (Fin.append a b))
    simpa [Real.norm_eq_abs] using h
  have hm : MeasurableSpace.comap (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i))
      inferInstance ≤ (inferInstance : MeasurableSpace (Fin (k + l) → X)) :=
    hr.comap_le
  have hint : Integrable F (Measure.pi fun _ : Fin (k + l) => P) := rvs_int_bdd _ hF hC
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint ?_ ?_ ?_).symm
  · intro s _ _
    exact (rvs_int_bdd (f := fun x : Fin (k + l) → X =>
      ∫ b, F (Fin.append (fun i : Fin k => x (Fin.castAdd l i)) b) ∂(Measure.pi fun _ : Fin l => P))
      _ (hfb_meas.comp hr) (fun x => hfb_bd _)).integrableOn
  · intro s hs _
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    have hs' : MeasurableSet ((fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) ⁻¹' B) :=
      hr hB
    have key : ∀ G : (Fin (k + l) → X) → ℝ,
        ∫ x in (fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) ⁻¹' B, G x
            ∂(Measure.pi fun _ : Fin (k + l) => P)
          = ∫ x, B.indicator (fun _ : Fin k → X => (1 : ℝ))
              ((fun x : Fin (k + l) → X => fun i : Fin k => x (Fin.castAdd l i)) x) * G x
              ∂(Measure.pi fun _ : Fin (k + l) => P) := by
      intro G
      rw [← integral_indicator hs']
      congr 1
      funext x
      by_cases h : (fun i : Fin k => x (Fin.castAdd l i)) ∈ B <;> simp [Set.indicator, h]
    have hind : Measurable (B.indicator (fun _ : Fin k → X => (1 : ℝ))) :=
      (measurable_const).indicator hB
    have hind_bd : ∀ a, |B.indicator (fun _ : Fin k → X => (1 : ℝ)) a| ≤ 1 := by
      intro a; by_cases h : a ∈ B <;> simp [Set.indicator, h]
    rw [key, key]
    rw [rvs_split_int k l P _ hind hind_bd (fun x => ∫ b, F (Fin.append
        (fun i : Fin k => x (Fin.castAdd l i)) b) ∂(Measure.pi fun _ : Fin l => P))
        (hfb_meas.comp hr) (fun x => hfb_bd _)]
    rw [rvs_split_int k l P _ hind hind_bd F hF hC]
    congr 1
    funext a
    congr 1
    simp only [rvsAppend_restrict]
    simp [integral_const]
  · exact ((hfb_meas.comp (comap_measurable _)).stronglyMeasurable).aestronglyMeasurable

end RieszChaos.ProofsB
