module

public import ChaosF.Section7.Proofs.OutAffineLabelVariation
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-! # Cumulative variation as an elapsed coordinate -/

@[expose] public section

namespace ChaosF.Proofs

open Set
open scoped ENNReal

/-- A continuous path with a variation bound has a continuous monotone elapsed
coordinate whose increments dominate its displacement. -/
theorem out_affine_elapsed {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (x : ℝ → ℝ) (hx : ContinuousOn x (Icc a b))
    (hv : ∀ m : ℕ, ∀ t : ℕ → ℝ, (∀ j ≤ m, t j ∈ Icc a b) → Monotone t →
      ∑ j ∈ Finset.range m, |x (t (j + 1)) - x (t j)| ≤ R) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧ MonotoneOn f (Icc a b) ∧ f b - f a ≤ R ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, |x v - x u| ≤ f v - f u := by
  have hV := out_affine_evariation_le x hv
  have hBV : BoundedVariationOn x (Icc a b) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  refine ⟨variationOnFromTo x (Icc a b) a,
    fun t ht => (hBV.continuousWithinAt_variationOnFromTo_iff ha ht).mpr (hx t ht),
    variationOnFromTo.monotoneOn hBV.locallyBoundedVariationOn ha, ?_, ?_⟩
  · rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab, inter_self]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV).trans_eq (ENNReal.toReal_ofReal hR)
  · intro u hu v hv
    have hv' : v ∈ Icc a b := ⟨hu.1.trans hv.1, hv.2⟩
    exact variationOnFromTo.abs_sub_le_sub_of_le hBV.locallyBoundedVariationOn ha hu hv' hv.1

end ChaosF.Proofs
