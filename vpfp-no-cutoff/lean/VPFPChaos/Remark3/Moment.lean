module

public import VPFPChaos.Remark3.Defs

/-! # Moment bounds of the initial data (Remark 3, R3.17)

`moment10_le`: `∫ |v|^{10} f_in ≤ C_α M_α`, from `|v|^{10} ≤ (120/α^5) e^{α|v|²}` (`x^5/5! ≤ e^x`). -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos
open scoped NNReal ENNReal

/-- The moment bound `∫ |v|^{10} f_in ≤ C_α M_α` (so `m_R(0^+) ≤ C_α M_α` uniformly in `R`). -/
theorem moment10_le {α : ℝ} (hα : 0 < α) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Geometry) (Mα Λ : ℝ) (fIn : Phase → ℝ),
    IsInitialDensity G α Mα Λ fIn → ∫ z in G.domain, ‖z.2‖ ^ 10 * fIn z ≤ C * Mα := by
  refine ⟨120 / α ^ 5, by positivity, fun G Mα Λ fIn hfI => ?_⟩
  set e : Phase → ℝ := fun z => Real.exp (α * ‖z.2‖ ^ 2) * fIn z with he
  have he0 : ∀ z, 0 ≤ e z := fun z => mul_nonneg (Real.exp_pos _).le (hfI.2.1 z)
  have hc : Continuous fun z : Phase => Real.exp (α * ‖z.2‖ ^ 2) := by fun_prop
  have hem : Measurable e := hc.measurable.mul hfI.1
  have hpt : ∀ v : Pos, ‖v‖ ^ 10 ≤ 120 / α ^ 5 * Real.exp (α * ‖v‖ ^ 2) := by
    intro v
    have h := Real.pow_div_factorial_le_exp (α * ‖v‖ ^ 2) (by positivity) 5
    have hf : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hf] at h
    have hid : ‖v‖ ^ 10 = (α * ‖v‖ ^ 2) ^ 5 / α ^ 5 := by
      field_simp
    rw [hid, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have hMα0 : 0 ≤ Mα := by
    by_contra hneg
    have hneg' : Mα < 0 := lt_of_not_ge hneg
    have h1 : (1 : ℝ≥0∞) ≤ ∫⁻ z, ENNReal.ofReal (e z) := by
      rw [← hfI.2.2.2.2.1]
      apply lintegral_mono
      intro z
      apply ENNReal.ofReal_le_ofReal
      simp only [he]
      nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ α * ‖z.2‖ ^ 2), hfI.2.1 z]
    have h2 := hfI.2.2.2.2.2
    rw [ENNReal.ofReal_eq_zero.2 hneg'.le] at h2
    have h3 : (1 : ℝ≥0∞) ≤ 0 := h1.trans h2
    exact absurd h3 (by simp)
  have hL : ∫⁻ z, ENNReal.ofReal (e z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfI.2.2.2.2.2
  have hint : Integrable e volume := by
    refine (integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp hem).aemeasurable hL).congr
      (ae_of_all _ fun z => ENNReal.toReal_ofReal (he0 z))
  have hmono : ∫ z in G.domain, ‖z.2‖ ^ 10 * fIn z ≤ ∫ z in G.domain, (120 / α ^ 5) * e z := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (by positivity) (hfI.2.1 z))
      ((hint.const_mul (120 / α ^ 5)).restrict) (ae_of_all _ fun z => ?_)
    have h := mul_le_mul_of_nonneg_right (hpt z.2) (hfI.2.1 z)
    simp only [he]
    linarith [h, mul_assoc (120 / α ^ 5) (Real.exp (α * ‖z.2‖ ^ 2)) (fIn z)]
  have hbound : ∫ z in G.domain, e z ≤ Mα := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ he0) hem.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hMα0 ?_
    exact le_trans (lintegral_mono' Measure.restrict_le_self le_rfl) hfI.2.2.2.2.2
  calc ∫ z in G.domain, ‖z.2‖ ^ 10 * fIn z ≤ ∫ z in G.domain, (120 / α ^ 5) * e z := hmono
    _ = (120 / α ^ 5) * ∫ z in G.domain, e z := integral_const_mul _ _
    _ ≤ (120 / α ^ 5) * Mα := mul_le_mul_of_nonneg_left hbound (by positivity)

end VPFPChaos.Remark3
