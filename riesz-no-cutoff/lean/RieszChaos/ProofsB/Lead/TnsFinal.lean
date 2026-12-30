module

public import RieszChaos.ProofsB.Lead.TnsMain

@[expose] public section
open MeasureTheory Set Real
open scoped InnerProduct InnerProductSpace RealInnerProductSpace
namespace RieszChaos.ProofsB

theorem lead_tensor_integral (q a b : Pos) (hq : q ≠ 0) :
    Integrable (fun y : Pos => ⟪a, rieszKernel 2 y⟫_ℝ * ⟪b, rieszKernel 2 (y + q)⟫_ℝ) ∧
    ∫ y : Pos, ⟪a, rieszKernel 2 y⟫_ℝ * ⟪b, rieszKernel 2 (y + q)⟫_ℝ
      = 2 * Real.pi / ‖q‖ * ⟪softPerpProjection q a, b⟫_ℝ := by
  obtain ⟨h1, h2⟩ := tns_main a b q hq
  refine ⟨h1, ?_⟩
  rw [h2, softPerpProjection_apply, inner_sub_left, real_inner_smul_left,
    real_inner_comm q a, real_inner_comm q b]
  ring

end RieszChaos.ProofsB

