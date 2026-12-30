module

public import RieszChaos.ProofsB.SoftReverse.SdgL2
public import RieszChaos.ProofsB.SoftReverse.SdgPic

/-! # Analytic helpers for the Volterra row estimate (prefix `sdg_`, item (1))

Joint continuity of parametric integrals, Cauchy-Schwarz in the time variable, and Fubini for an
interval integral against a probability measure on `Phase`. All functions are globally continuous and
bounded; the clamping to the time interval is done by the caller. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Continuity of a parametric integral over `Phase` in a topological parameter. -/
lemma sdg_cont_joint {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] (K : X → Phase → ℝ)
    (hK : Continuous (fun p : X × Phase => K p.1 p.2)) {B : ℝ} (hB : ∀ x w, |K x w| ≤ B) :
    Continuous (fun x => ∫ w, K x w ∂μ) := by
  refine continuous_of_dominated (bound := fun _ => B) (fun x => ?_)
    (fun x => Filter.Eventually.of_forall fun w => ?_) (integrable_const B)
    (Filter.Eventually.of_forall fun w => ?_)
  · exact (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact hB x w
  · exact hK.comp (continuous_id.prodMk continuous_const)

/-- Cauchy-Schwarz in the time variable: `(∫_s^t f)² ≤ (t - s) ∫_s^t f²` for continuous `f`. -/
lemma sdg_int_cs (f : ℝ → ℝ) (hf : Continuous f) {s t : ℝ} (hst : s ≤ t) :
    (∫ u in s..t, f u) ^ 2 ≤ (t - s) * ∫ u in s..t, f u ^ 2 := by
  have hf2 : Continuous fun u => f u ^ 2 := hf.pow 2
  have key : ∀ x : ℝ, ∫ u in s..t, (f u ^ 2 - 2 * x * f u + x ^ 2) = (∫ u in s..t, f u ^ 2)
      - 2 * x * (∫ u in s..t, f u) + x ^ 2 * (t - s) := by
    intro x
    have hA : IntervalIntegrable (fun u => f u ^ 2 - 2 * x * f u) volume s t :=
      ((hf2.sub (continuous_const.mul hf))).intervalIntegrable _ _
    have hB : IntervalIntegrable (fun u => 2 * x * f u) volume s t :=
      (continuous_const.mul hf).intervalIntegrable _ _
    have hC : IntervalIntegrable (fun _ : ℝ => x ^ 2) volume s t := continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hA hC,
      intervalIntegral.integral_sub (hf2.intervalIntegrable _ _) hB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp [smul_eq_mul]; ring
  apply sdg_disc
  intro x
  have h0 : 0 ≤ ∫ u in s..t, (f u - x) ^ 2 :=
    intervalIntegral.integral_nonneg hst (fun u _ => sq_nonneg _)
  have e : ∀ u, (f u - x) ^ 2 = f u ^ 2 - 2 * x * f u + x ^ 2 := fun u => by ring
  simp_rw [e] at h0
  rw [key x] at h0
  linarith

/-- Fubini for an interval integral against the probability measure on `Phase`. -/
lemma sdg_fubini_int (F : ℝ → Phase → ℝ) (hF : Continuous (fun p : ℝ × Phase => F p.1 p.2))
    {B : ℝ} (hB : ∀ u w, |F u w| ≤ B) {s t : ℝ} (hst : s ≤ t) :
    ∫ w, (∫ u in s..t, F u w) ∂μ = ∫ u in s..t, ∫ w, F u w ∂μ := by
  simp only [intervalIntegral.integral_of_le hst]
  haveI : IsFiniteMeasure (volume.restrict (Ioc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint : Integrable (fun p : Phase × ℝ => F p.2 p.1) (μ.prod (volume.restrict (Ioc s t))) := by
    refine Integrable.of_bound ((hF.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable)
      B (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact hB p.2 p.1
  exact integral_integral_swap hint

end RieszChaos.ProofsB
