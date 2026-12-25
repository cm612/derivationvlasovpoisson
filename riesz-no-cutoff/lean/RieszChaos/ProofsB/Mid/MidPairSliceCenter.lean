module

public import RieszChaos.ProofsB.Mid.MidScalarDerivativeCenter

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Exact centering of either coordinate derivative of a centered
scalar pair kernel, including the manuscript's h multiplier. -/
theorem mid_pair_slice_center {μ : Measure Phase} [IsProbabilityMeasure μ]
    (p : Phase→Phase→ℝ) (hp : Measurable (Function.uncurry p))
    (hcenter : ∀ i,∫ j,p i j ∂μ=0)
    (xslot : Bool) (a : ℝ) {B D : ℝ}
    (hpb : ∀ i j,‖p i j‖≤B)
    (hpd : ∀ i j : Phase,Differentiable ℝ (fun v : Pos=>p (if xslot then (v,i.2) else (i.1,v)) j))
    (hDm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (if xslot then (v,q.1.2) else (q.1.1,v)) q.2) (if xslot then q.1.1 else q.1.2)))
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (if xslot then (v,i.2) else (i.1,v)) j) (if xslot then i.1 else i.2)‖≤D) :
    ∀ i : Phase, (∫ j,a • fderiv ℝ (fun v : Pos=>p (if xslot then (v,i.2) else (i.1,v)) j) (if xslot then i.1 else i.2) ∂μ)=0 := by
  intro i
  rw [integral_smul]
  have hzero : (∫ j,fderiv ℝ (fun v : Pos=>p (if xslot then (v,i.2) else (i.1,v)) j) (if xslot then i.1 else i.2) ∂μ)=0 := by
    cases xslot
    · simp only [Bool.false_eq_true,if_false] at *
      exact mid_scalar_derivative_center (μ:=μ) (fun v j=>p (i.1,v) j)
        (fun v=>hp.comp ((measurable_const (a:=(i.1,v))).prodMk measurable_id))
        (fun v j=>hpb (i.1,v) j) (fun v j=>hpd i j v)
        (fun v=>hDm.comp ((measurable_const (a:=(i.1,v))).prodMk measurable_id))
        (fun v j=>hDb (i.1,v) j) (fun v=>hcenter (i.1,v)) i.2
    · simp only [if_true] at *
      exact mid_scalar_derivative_center (μ:=μ) (fun v j=>p (v,i.2) j)
        (fun v=>hp.comp ((measurable_const (a:=(v,i.2))).prodMk measurable_id))
        (fun v j=>hpb (v,i.2) j) (fun v j=>hpd i j v)
        (fun v=>hDm.comp ((measurable_const (a:=(v,i.2))).prodMk measurable_id))
        (fun v j=>hDb (v,i.2) j) (fun v=>hcenter (v,i.2)) i.1
  rw [hzero,smul_zero]

end RieszChaos.ProofsB
