module

public import RieszChaos.ProofsB.Mid.MidN8ForcePower
public import RieszChaos.ProofsB.Mid.MidN8OuterUniform

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Centering preserves the exact second row scale. In fact this
is the variance identity, with no factor 4 needed. -/
theorem mid_centered_vector_row {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : X→Pos) (hF : Integrable F μ) (h2 : Integrable (fun x=>‖F x‖^2) μ) :
    ∫ x,‖F x-(∫ y,F y ∂μ)‖^2 ∂μ=
      (∫ x,‖F x‖^2 ∂μ)-‖∫ y,F y ∂μ‖^2 := by
  let m := ∫ y,F y ∂μ
  have hinner : Integrable (fun x=>inner ℝ m (F x)) μ := hF.inner_const m |>.congr (ae_of_all _ fun x=>real_inner_comm _ _)
  have hmean : ∫ x,inner ℝ m (F x) ∂μ=‖m‖^2 := by
    rw [integral_inner hF,real_inner_self_eq_norm_sq]
  have he (x : X) : ‖F x-m‖^2=‖F x‖^2+‖m‖^2-2*inner ℝ m (F x) := by
    rw [norm_sub_sq_real,real_inner_comm]
    ring
  change (∫ x,‖F x-m‖^2 ∂μ)=_
  simp_rw [he]
  have hsum : Integrable (fun x=>‖F x‖^2+‖m‖^2) μ := h2.add (integrable_const _)
  rw [integral_sub hsum (hinner.const_mul 2),
    integral_add h2 (integrable_const (‖m‖^2)),integral_const_mul,hmean]
  simp only [integral_const,probReal_univ,one_smul]
  change _ = _ - ‖m‖^2
  ring

end RieszChaos.ProofsB
