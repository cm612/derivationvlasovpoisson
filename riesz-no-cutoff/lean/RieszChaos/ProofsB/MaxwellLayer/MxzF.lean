module

public import RieszChaos.ProofsB.MaxwellLayer.MxzE
public import RieszChaos.ProofsB.MaxwellLayer.MxzD

/-! # The residual of the truncated energy at one time: integrability and the `L¹` bound -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- An integrable function equal almost everywhere to a sum of four integrable functions is
integrable, and its `L¹` norm is at most the sum of the four `L¹` norms. -/
theorem mxz_sum_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F X₁ X₂ X₃ X₄ : Ω → ℝ}
    (h₁ : Integrable X₁ μ) (h₂ : Integrable X₂ μ) (h₃ : Integrable X₃ μ) (h₄ : Integrable X₄ μ)
    (hF : ∀ᵐ Z ∂μ, F Z = X₁ Z + X₂ Z + X₃ Z + X₄ Z) :
    Integrable F μ ∧ ∫ Z, |F Z| ∂μ ≤
      ∫ Z, |X₁ Z| ∂μ + ∫ Z, |X₂ Z| ∂μ + ∫ Z, |X₃ Z| ∂μ + ∫ Z, |X₄ Z| ∂μ := by
  have hsum : Integrable (fun Z => X₁ Z + X₂ Z + X₃ Z + X₄ Z) μ :=
    ((h₁.add h₂).add h₃).add h₄
  have hFi : Integrable F μ := hsum.congr (hF.mono fun Z h => h.symm)
  refine ⟨hFi, ?_⟩
  have hR : Integrable (fun Z => |X₁ Z| + |X₂ Z| + |X₃ Z| + |X₄ Z|) μ :=
    ((h₁.abs.add h₂.abs).add h₃.abs).add h₄.abs
  have habs : ∫ Z, |F Z| ∂μ ≤ ∫ Z, (|X₁ Z| + |X₂ Z| + |X₃ Z| + |X₄ Z|) ∂μ := by
    refine integral_mono_ae hFi.abs hR (hF.mono fun Z h => ?_)
    show |F Z| ≤ |X₁ Z| + |X₂ Z| + |X₃ Z| + |X₄ Z|
    rw [h]
    have e1 := abs_add_le (X₁ Z + X₂ Z + X₃ Z) (X₄ Z)
    have e2 := abs_add_le (X₁ Z + X₂ Z) (X₃ Z)
    have e3 := abs_add_le (X₁ Z) (X₂ Z)
    linarith
  have e1 : ∫ Z, (|X₁ Z| + |X₂ Z| + |X₃ Z| + |X₄ Z|) ∂μ =
      ∫ Z, (|X₁ Z| + |X₂ Z| + |X₃ Z|) ∂μ + ∫ Z, |X₄ Z| ∂μ :=
    integral_add ((h₁.abs.add h₂.abs).add h₃.abs) h₄.abs
  have e2 : ∫ Z, (|X₁ Z| + |X₂ Z| + |X₃ Z|) ∂μ = ∫ Z, (|X₁ Z| + |X₂ Z|) ∂μ + ∫ Z, |X₃ Z| ∂μ :=
    integral_add (h₁.abs.add h₂.abs) h₃.abs
  have e3 : ∫ Z, (|X₁ Z| + |X₂ Z|) ∂μ = ∫ Z, |X₁ Z| ∂μ + ∫ Z, |X₂ Z| ∂μ :=
    integral_add h₁.abs h₂.abs
  refine habs.trans (le_of_eq ?_)
  rw [e1, e2, e3]

end RieszChaos.ProofsB.Mxw
