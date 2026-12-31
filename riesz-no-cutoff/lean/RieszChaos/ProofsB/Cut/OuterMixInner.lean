module
public import RieszChaos.ProofsB.Cut.OuterMixForce

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped InnerProductSpace

theorem cut_outer_inner_center {μ : Measure Phase} {F : Pos → Pos → Pos}
    (J : Phase → Pos) (h : ∀ x, Integrable (fun z : Phase => F x (position z)) μ ∧
      (∫ z : Phase, F x (position z) ∂μ) = 0) (z : Phase) :
    Integrable (fun w : Phase => ⟪J z,F (position z) (position w)⟫_ℝ) μ ∧
    (∫ w : Phase, ⟪J z,F (position z) (position w)⟫_ℝ ∂μ) = 0 := by
  obtain ⟨hi,he⟩ := h (position z)
  refine ⟨hi.const_inner (J z),?_⟩
  rw [integral_inner hi,he,inner_zero_right]

end RieszChaos.ProofsB
