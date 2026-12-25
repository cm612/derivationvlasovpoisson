module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Truncation of a slow test to its active interval -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

noncomputable def lngC_slow_gate (s t : ℝ) (F : ℝ → ℝ) (u : ℝ) :=
  if s ≤ u ∧ u < t then F u else 0

lemma lngC_slow_gate_int {σ τ : ℝ} (hστ : σ ≤ τ) (s t : ℝ) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc σ τ)) :
    IntervalIntegrable (lngC_slow_gate s t F) volume σ τ := by
  have he : lngC_slow_gate s t F = (Ico s t).indicator F := by
    funext u
    by_cases h : s ≤ u ∧ u < t <;> simp [lngC_slow_gate, indicator, h]
  rw [he, intervalIntegrable_iff_integrableOn_Ioc_of_le hστ]
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ico

lemma lngC_slow_gate_le {σ τ : ℝ} (hστ : σ ≤ τ) (s t : ℝ) {F : ℝ → ℝ}
    (_hc : ContinuousOn F (Icc σ τ))
    {B : ℝ} (hb : 0 ≤ B)
    (h : max σ s ≤ min τ t → (∫ u in max σ s..min τ t, F u) ≤ B) :
    (∫ u in σ..τ, lngC_slow_gate s t F u) ≤ B := by
  have he : (∫ u in σ..τ, lngC_slow_gate s t F u) =
      ∫ u in σ..τ, (Ioo s t).indicator F u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) s] with u hu _
    unfold lngC_slow_gate
    simp only [indicator, mem_Ioo, lt_iff_le_and_ne]
    simp [ne_comm.mp hu]
  rw [he, intervalIntegral.integral_of_le hστ, integral_Ioc_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo]
  change (∫ u in Ioo (max σ s) (min τ t), F u) ≤ B
  by_cases hov : max σ s ≤ min τ t
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hov]
    exact h hov
  · rw [Ioo_eq_empty (fun hlt => hov (le_of_lt hlt)), setIntegral_empty]
    exact hb

end ChaosF.Proofs
