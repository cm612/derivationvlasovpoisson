module

public import RieszChaos.ProofsB.Mid.MidVelocityTransferBound
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped InnerProduct InnerProductSpace
set_option backward.isDefEq.respectTransparency true

/-- Joint measurability of the transferred vector coefficient from
the measurable two-mark kernel and its true velocity derivative. -/
theorem mid_velocity_transfer_measurable {α T : ℝ} {f : ℝ→Phase→ℝ}
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s∈profileTimeInterval T)
    (U : Phase→Phase→Pos) (hU : Measurable (Function.uncurry U))
    (hD : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>U (q.1.1,v) q.2) q.1.2)) :
    Measurable (fun q : Phase×Phase=>midVelocityTransfer f s (fun z=>U z q.2) q.1) := by
  let D (q : Phase×Phase) := fderiv ℝ (fun v : Pos=>U (q.1.1,v) q.2) q.1.2
  let e := midVelocityBasis
  have hψ : Measurable (fun q : Phase×Phase=>velocityScore f s q.1) :=
    (RieszChaos.Proofs.pr_score_continuous hbase.toC2 hs).measurable.comp measurable_fst
  have hcoord (j : Fin 3) : Measurable (fun q : Phase×Phase=>
       ⟪velocityScore f s q.1,e j⟫_ℝ * ⟪e j,U q.1 q.2⟫_ℝ + ⟪e j,D q (e j)⟫_ℝ) := by
    have h1 : Measurable (fun q : Phase×Phase=>⟪velocityScore f s q.1,e j⟫_ℝ) := hψ.inner measurable_const
    have h2 : Measurable (fun q : Phase×Phase=>⟪e j,U q.1 q.2⟫_ℝ) := measurable_const.inner hU
    have h3 : Measurable (fun q : Phase×Phase=>D q (e j)) := (continuous_id.clm_apply continuous_const).measurable.comp hD
    exact (h1.mul h2).add (measurable_const.inner h3)
  exact (Finset.measurable_sum _ (fun j _=>hcoord j)).neg

end RieszChaos.ProofsB
