module

public import RieszChaos.ProofsB.Mid.MidTransferMeas
public import RieszChaos.ProofsB.N2.N2MainL1

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000

/-- Target row of the exact transferred coefficient under the physical
law. It uses first rows only and preserves the sum of their rates. -/
theorem mid_velocity_transfer_row {α T : ℝ} {f : ℝ→Phase→ℝ}
    (hbase : BaseProfile α T f) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ U : Phase→Phase→Pos,
      Measurable (Function.uncurry U)→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>U (q.1.1,v) q.2) q.1.2)→
      ∀ M D : ℝ, RowL1Bound (vlasovMeasure f s) U M→
      (∀ k : Phase, Integrable (fun i : Phase=>‖fderiv ℝ (fun v : Pos=>U (i.1,v) k) i.2‖) (vlasovMeasure f s) ∧
        (∫ i : Phase,‖fderiv ℝ (fun v : Pos=>U (i.1,v) k) i.2‖ ∂(vlasovMeasure f s))≤D)→
      ∀ k : Phase,
      Integrable (fun i=>|midVelocityTransfer f s (fun z=>U z k) i|) (vlasovMeasure f s) ∧
      (∫ i,|midVelocityTransfer f s (fun z=>U z k) i| ∂(vlasovMeasure f s))≤C*(M+D) := by
  obtain ⟨C,hC,H⟩ := mid_velocity_transfer_bound hbase
  refine ⟨C,hC,?_⟩
  intro s hs U hUm hDm M D hU hD k
  let μ := vlasovMeasure f s
  let W (i : Phase) := |midVelocityTransfer f s (fun z=>U z k) i|
  let F (i : Phase) := ‖U i k‖
  let G (i : Phase) := ‖fderiv ℝ (fun v : Pos=>U (i.1,v) k) i.2‖
  have hWm : Measurable W := ((mid_velocity_transfer_measurable hbase hs U hUm hDm).comp (measurable_id.prodMk measurable_const)).abs
  have hI : Integrable (fun i=>C*(F i+G i)) μ := ((hU.2.1 k).add (hD k).1).const_mul _
  have hWI : Integrable W μ := hI.mono' hWm.aestronglyMeasurable (ae_of_all _ fun i=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (abs_nonneg _)]
    exact H s hs (fun z=>U z k) i)
  refine ⟨hWI,(integral_mono hWI hI (fun i=>H s hs (fun z=>U z k) i)).trans ?_⟩
  rw [integral_const_mul]
  have he := integral_add (hU.2.1 k) (hD k).1
  change (∫ i,F i+G i ∂μ)=(∫ i,F i ∂μ)+∫ i,G i ∂μ at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add (hU.2.2.2 k) (hD k).2) hC

end RieszChaos.ProofsB
