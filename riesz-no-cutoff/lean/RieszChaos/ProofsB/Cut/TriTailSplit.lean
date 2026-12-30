module

public import RieszChaos.ProofsB.Cut.CutMicroRows

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- Combine the good-set bound and the discarded-tail bound for a
nonnegative row integrand, then return to the ordinary expectation. -/
theorem cut_tri_tail_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Set Ω) (hG : MeasurableSet G) (F : Ω → ℝ) (hF : ∀ x, 0 ≤ F x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : (∫⁻ x in G, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal A)
    (hb : (∫⁻ x in Gᶜ, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B) :
    ∫ x, F x ∂μ ≤ A + B := by
  have hm : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal (A + B) := by
    rw [← lintegral_add_compl _ hG, ENNReal.ofReal_add hA hB]
    exact add_le_add hg hb
  calc
    _ ≤ (∫⁻ x, ENNReal.ofReal (F x) ∂μ).toReal := by
      have h := norm_integral_le_lintegral_norm (μ := μ) F
      simp only [Real.norm_eq_abs, abs_of_nonneg (hF _)] at h
      exact (le_abs_self _).trans h
    _ ≤ _ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hA hB))

end RieszChaos.ProofsB
