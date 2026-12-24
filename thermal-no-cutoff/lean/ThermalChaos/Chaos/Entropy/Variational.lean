module
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section
namespace ThermalChaos.ChaosProofs
open MeasureTheory InformationTheory Set Filter
open scoped ENNReal Topology

/-- Gibbs variational inequality restricted to a support of P. On the excluded region use
a penalty tending to minus infinity, rather than setting the test to zero (which would
add the unwanted Q-mass of the complement to the partition integral). -/
theorem gibbs_on_support {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hvar : ∀ f : α → ℝ, Measurable f → Integrable f P → Integrable (fun x=>Real.exp (f x)) Q →
      ∫ x, f x ∂P ≤ (klDiv P Q).toReal + Real.log (∫ x, Real.exp (f x) ∂Q))
    (S : Set α) (hS : MeasurableSet S) (hPS : ∀ᵐ x ∂P, x ∈ S)
    (f : α → ℝ) (hf : Measurable f) (b : ℝ) (hb : ∀ x, |f x| ≤ b)
    (Cr : ℝ) (hCr : 1 ≤ Cr)
    (hR : ∫⁻ x, S.indicator (fun x=>ENNReal.ofReal (Real.exp (f x))) x ∂Q ≤ ENNReal.ofReal Cr) :
    ∫ x, f x ∂P ≤ (klDiv P Q).toReal + Real.log Cr := by
  classical
  have hmain (n : ℕ) : ∫ x, f x ∂P ≤ (klDiv P Q).toReal + Real.log (Cr+Real.exp (-(n:ℝ))) := by
    let fn : α → ℝ := fun x=>if x ∈ S then f x else -(n:ℝ)
    have hfm : Measurable fn := hf.piecewise hS measurable_const
    have hfnP : Integrable fn P := by
      apply (integrable_const (b+n)).mono' hfm.aestronglyMeasurable
      filter_upwards [] with x
      unfold fn
      split_ifs
      · rw [Real.norm_eq_abs]; exact (hb x).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])
      · simp; linarith [hb x,abs_nonneg (f x)]
    have hfexp : Integrable (fun x=>Real.exp (fn x)) Q := by
      apply (integrable_const (Real.exp (b+n))).mono' hfm.exp.aestronglyMeasurable
      filter_upwards [] with x
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      unfold fn
      split_ifs
      · linarith [le_abs_self (f x),hb x]
      · linarith [hb x,abs_nonneg (f x),Nat.cast_nonneg (α:=ℝ) n]
    have hG := hvar fn hfm hfnP hfexp
    have hEq : (∫ x, fn x ∂P) = ∫ x, f x ∂P := by
      apply integral_congr_ae
      exact hPS.mono fun x hx=>by simp [fn,hx]
    rw [hEq] at hG
    apply hG.trans
    apply add_le_add_right
    have hpos : 0 < ∫ x, Real.exp (fn x) ∂Q := by
      apply integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun x=>(Real.exp_pos _).le) hfexp |>.2
      simp [Function.support,Real.exp_ne_zero]
    apply Real.log_le_log hpos
    have hbound : ∫⁻ x, ENNReal.ofReal (Real.exp (fn x)) ∂Q ≤ ENNReal.ofReal (Cr+Real.exp (-(n:ℝ))) := by
      calc
        _ ≤ ∫⁻ x, S.indicator (fun x=>ENNReal.ofReal (Real.exp (f x))) x + ENNReal.ofReal (Real.exp (-(n:ℝ))) ∂Q := by
          apply lintegral_mono
          intro x
          unfold fn
          by_cases hx : x ∈ S
          · simp [hx]
          · simp [hx]
        _ = (∫⁻ x, S.indicator (fun x=>ENNReal.ofReal (Real.exp (f x))) x ∂Q) +
              ENNReal.ofReal (Real.exp (-(n:ℝ))) := by
          rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
        _ ≤ _ := by rw [ENNReal.ofReal_add (by linarith) (Real.exp_pos _).le]; gcongr
    rw [←ofReal_integral_eq_lintegral_ofReal hfexp (Filter.Eventually.of_forall fun x=>(Real.exp_pos _).le)] at hbound
    exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp hbound
  have ht : Tendsto (fun n : ℕ=>(klDiv P Q).toReal + Real.log (Cr+Real.exp (-(n:ℝ)))) atTop (𝓝 ((klDiv P Q).toReal+Real.log Cr)) := by
    have hh : Tendsto (fun n : ℕ=>Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have h' := hh.const_add Cr
    rw [add_zero] at h'
    exact ((Real.continuousAt_log (by linarith : Cr ≠ 0)).tendsto.comp h').const_add _
  exact ge_of_tendsto' ht hmain

end ThermalChaos.ChaosProofs
