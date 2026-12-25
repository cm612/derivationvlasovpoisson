module

public import RieszChaos.ProofsB.Mid.MidPairVelocitySlice

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Pair differentiability and directional bound imply all scalar
velocity-slice legitimacy inputs of vector IBP, with no alteration
of the constant. -/
theorem mid_pair_velocity_reg (p : Phase→Phase→ℝ)
    (hp : Differentiable ℝ (Function.uncurry p)) {M : ℝ} (hM : 0≤M)
    (hb : ∀ i j : Phase,∀ v : Pos,‖fderiv ℝ (Function.uncurry p) (i,j) ((0,v),0)‖≤M*‖v‖) :
    (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
    Measurable (Function.uncurry p) ∧
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2) ∧
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤M) := by
  letI : ContinuousSMul ℝ Phase := Prod.continuousSMul
  letI : ContinuousSMul ℝ (Phase×Phase) := Prod.continuousSMul
  let E : Pos→L[ℝ] (Phase×Phase) := (ContinuousLinearMap.inr ℝ Pos Pos).prod 0
  have hEq (i j : Phase) : fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2 =
      (fderiv ℝ (Function.uncurry p) (i,j)).comp E := (mid_pair_velocity_slice p hp i j).fderiv
  have hm : Measurable (fun q : Phase×Phase=>fderiv ℝ (Function.uncurry p) q) := measurable_fderiv _ _
  have hmeas : Measurable (fun q : Phase×Phase=>(fderiv ℝ (Function.uncurry p) q).comp E) :=
    (continuous_id.clm_comp continuous_const).measurable.comp hm
  refine ⟨fun x j v=>(mid_pair_velocity_slice p hp (x,v) j).differentiableAt,hp.continuous.measurable,?_,?_⟩
  · simp_rw [hEq]
    exact hmeas
  · intro i j
    rw [hEq]
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro v
    change ‖fderiv ℝ (Function.uncurry p) (i,j) ((0,v),0)‖≤M*‖v‖
    exact hb i j v

end RieszChaos.ProofsB
