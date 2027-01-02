module

public import VPFPChaos.Tracking.H2.Close.DynTimeA0

/-!
# H2 closing, step A1: joint measurability and Lipschitz continuity in time

Helpers for the time-dependent surviving inequality: the killing integral `A` is Lipschitz in
time, and the paths `Z`, `A`, `b`, `c` are jointly measurable in `(time, sample)`, with time
restricted to `ℝ` through `toNNReal`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- A bounded measurable real function is interval integrable. -/
theorem trkH2c_intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have hint : ∀ x y : ℝ, IntervalIntegrable f volume x y := by
    intro x y
    refine ⟨?_, ?_⟩ <;>
    · refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
      · exact (measure_Ioc_lt_top).ne
      · exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z
  exact hint a b

/-- The killing integral is Lipschitz in time with constant `Cc`. -/
theorem trkH2c_A_lip {ζ : Samp U N → ℝ≥0∞} {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2) (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (p : Samp U N) (s t : ℝ≥0) : |A t p - A s p| ≤ Cc * |(t : ℝ) - s| := by
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hcb 0 p)
  have hmeas : Measurable fun u : ℝ => (if live (ζ p) u then c u.toNNReal p else 0) := by
    have hset : MeasurableSet {u : ℝ | live (ζ p) u} := by
      have h : {u : ℝ | live (ζ p) u} = {u : ℝ | (u.toNNReal : ℝ≥0∞) < ζ p} := rfl
      rw [h]
      exact measurableSet_lt (measurable_real_toNNReal.coe_nnreal_ennreal) measurable_const
    refine Measurable.ite hset ?_ measurable_const
    exact hcm.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hb : ∀ u : ℝ, |(if live (ζ p) u then c u.toNNReal p else 0)| ≤ Cc := by
    intro u
    split_ifs
    · exact hcb _ _
    · simpa using hCc
  have hI := trkH2c_intervalIntegrable_of_bdd hmeas hb
  rw [hAdef p s, hAdef p t, intervalIntegral.integral_interval_sub_left (hI 0 t) (hI 0 s)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ => (if live (ζ p) u then c u.toNNReal p else 0)) (a := (s : ℝ)) (b := (t : ℝ))
    (C := Cc) (fun u _ => by rw [Real.norm_eq_abs]; exact hb u)
  rw [Real.norm_eq_abs] at h
  exact h

end VPFPChaos.Tracking.H2.Close
