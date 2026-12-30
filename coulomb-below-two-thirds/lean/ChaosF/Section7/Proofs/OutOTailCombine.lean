module

public import ChaosF.Section7.Proofs.OutOTailJoin

/-! # Common confidence event for two summands in a partial row -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped ENNReal

theorem out_o_join_mean {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {ν : Measure (Config N)} {a s A B : ℝ} (hp : 1 ≤ likelihoodScale N)
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g r : Config N → Phase → ℝ) (hm : Measurable (Function.uncurry r))
    (hf : Measurable (Function.uncurry f))
    (hu : ∀ Z x, 0 ≤ f Z x ∧ 0 ≤ g Z x ∧ r Z x ≤ s * (f Z x + g Z x))
    (h₁ : SampleGood (a+1) 1 ν {Z | (∫⁻ x, ENNReal.ofReal (f Z x) ∂μ) ≤ ENNReal.ofReal A})
    (h₂ : SampleGood (a+1) 1 ν {Z | (∫⁻ x, ENNReal.ofReal (g Z x) ∂μ) ≤ ENNReal.ofReal B})
    {C : ℝ} (hc : s*(A+B) ≤ C) :
    SampleGood a 1 ν {Z | (∫⁻ x, ENNReal.ofReal (r Z x) ∂μ) ≤ ENNReal.ofReal C} := by
  have hi := tasm_sampleGood_inter a hp ν _ _ h₁ h₂
  refine ⟨measurableSet_le (hm.ennreal_ofReal.lintegral_prod_right' (ν:=μ)) measurable_const,
    le_trans (measure_mono (compl_subset_compl.mpr ?_)) hi.2⟩
  intro Z hZ
  have hfZ : Measurable (fun x => f Z x) := hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ x, ENNReal.ofReal (r Z x) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal s * (ENNReal.ofReal (f Z x) + ENNReal.ofReal (g Z x)) ∂μ := by
      apply lintegral_mono
      intro x
      obtain ⟨h₁,h₂,h₃⟩ := hu Z x
      refine (ENNReal.ofReal_le_ofReal h₃).trans_eq ?_
      rw [ENNReal.ofReal_mul hs,ENNReal.ofReal_add h₁ h₂]
    _ ≤ ENNReal.ofReal (s*(A+B)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hfZ.ennreal_ofReal,
        ENNReal.ofReal_mul hs,ENNReal.ofReal_add hA hB]
      exact mul_le_mul_of_nonneg_left (add_le_add hZ.1 hZ.2) bot_le
    _ ≤ _ := ENNReal.ofReal_le_ofReal hc

end ChaosF.Proofs
