module

public import RieszChaos.ProofsB.Cut.CoulSliceField

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

/-- The field of a kernel is bounded by the first norm of the kernel under the law. -/
theorem cut_coul_mix_field_bound
    {f : ℝ → Phase → ℝ} {s : ℝ} (hf : Measurable (f s)) (hn : ∀ z, 0 ≤ f s z)
    [IsProbabilityMeasure (vlasovMeasure f s)]
    {C : ℝ≥0∞} (hC : C ≠ ⊤) {K : Pos → Pos} {x : Pos}
    (hi : Integrable (fun z : Phase => K (x-position z)) (vlasovMeasure f s))
    (hC' : (∫⁻ z : Phase, ENNReal.ofReal ‖K (x-position z)‖ ∂vlasovMeasure f s) ≤ C) :
    ‖∫ y : Pos, spatialDensity f s y • K (x-y)‖ ≤ C.toReal := by
  rw [← cut_slice_kernel_fubini hf hn (fun y => K (x-y)) hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _),
    ENNReal.ofReal_toReal hC]
  exact hC'

end RieszChaos.ProofsB
