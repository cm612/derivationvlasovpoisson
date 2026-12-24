module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- A suffix visit forces a forward occupation of length `δ`. Extend
only the right endpoint, preserving disjoint interiors with the step
that supplies the repeated impulse. -/
theorem signed_suffix_visit_occupation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X V : ℝ → E) (a b δ U R : ℝ) (hδ : 0 ≤ δ) (hU : 0 ≤ U) (hUR : U*δ ≤ R)
    (hX : ∀ t ∈ Icc a (b+δ), HasDerivAt X (V t) t)
    (hV : ∀ t ∈ Icc a (b+δ), ‖V t‖ ≤ U)
    {t₀ : ℝ} (ht₀ : t₀∈Icc a b) (hx₀ : ‖X t₀‖ ≤ R) :
    ENNReal.ofReal δ ≤ volume {t ∈ Icc a (b+δ) | ‖X t‖ ≤ 2*R} := by
  have ht₀' : t₀∈Icc a (b+δ) := ⟨ht₀.1,by linarith [ht₀.2]⟩
  have hs : Icc t₀ (t₀+δ) ⊆ {t ∈ Icc a (b+δ) | ‖X t‖ ≤ 2*R} := by
    intro t ht
    have ht' : t ∈ Icc a (b+δ) := ⟨ht₀.1.trans ht.1,by linarith [ht.2,ht₀.2]⟩
    refine ⟨ht',?_⟩
    have he : ‖X t-X t₀‖ ≤ U*|t-t₀| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f:=X) (f':=V) (s:=Icc a (b+δ)) (fun u hu => (hX u hu).hasDerivWithinAt)
        hV (convex_Icc _ _) ht₀' ht'
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at he
    have hh := mul_le_mul_of_nonneg_left (show t-t₀ ≤ δ by linarith [ht.2]) hU
    have htri := norm_add_le (X t-X t₀) (X t₀)
    rw [sub_add_cancel] at htri
    linarith
  calc
    _ = volume (Icc t₀ (t₀+δ)) := by rw [Real.volume_Icc]; congr 1; ring
    _ ≤ _ := measure_mono hs

end ChaosF.S7
