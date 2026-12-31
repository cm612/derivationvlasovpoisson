module

public import RieszChaos.ProofsB.Mid.MidScalarDerivativeCenter
public import RieszChaos.ProofsB.Mid.MidRieszCenter
public import RieszChaos.ProofsB.Mid.MidE2MarkedEval

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory

/-- The corrected primitive supplies the outer zero-mean field by its
own exact centring and a fixed-window derivative bound. -/
theorem cut_mark_outer_center {μ : Measure Phase} [IsProbabilityMeasure μ]
    (p : Phase → Phase → ℝ) {A B : ℝ}
    (hp : Measurable (Function.uncurry p))
    (hpb : ∀ i j, ‖p i j‖ ≤ A)
    (hd : ∀ x v j, DifferentiableAt ℝ (fun w : Pos => p (x,w) j) v)
    (hD : Measurable (Function.uncurry (midMarkedGradient p false)))
    (hDb : ∀ i j, ‖midMarkedGradient p false i j‖ ≤ B)
    (hc : ∀ i, ∫ j, p i j ∂μ = 0) (i : Phase) :
    (∫ j, midRieszCLM (midMarkedGradient p false i j) ∂μ) = 0 := by
  have hp' (v : Pos) : Measurable (fun j => p (i.1,v) j) :=
    hp.comp (measurable_const.prodMk measurable_id)
  have hD' (v : Pos) : Measurable (fun j => midMarkedGradient p false (i.1,v) j) :=
    hD.comp (measurable_const.prodMk measurable_id)
  apply mid_riesz_center _ (hD' i.2) (hDb i)
  exact mid_scalar_derivative_center (fun v j => p (i.1,v) j)
    hp' (fun v j => hpb (i.1,v) j) (hd i.1)
    hD' (fun v j => hDb (i.1,v) j) (fun v => hc (i.1,v)) i.2

end RieszChaos.ProofsB
