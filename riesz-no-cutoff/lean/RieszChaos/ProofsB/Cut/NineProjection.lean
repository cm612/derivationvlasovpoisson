module
public import RieszChaos.ProofsB.Cut.NineBounded
public import RieszChaos.ProofsB.Cut.NineTransferRow

public import RieszChaos.ProofsB.Mid.MidBoundedVectorIBP
public import RieszChaos.ProofsB.Mid.MidTransferMeas
public import RieszChaos.ProofsB.Mid.MidIProjectionNorm

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 750000 in
theorem cut_nine_vector_i_projection_of_rows {f : ℝ→Phase→ℝ} {s K : ℝ} (L : cut_nine_slice f s K)
    (p : Phase→Phase→ℝ) (U : Phase→Phase→Pos)
    (hp : ∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j))
    (hU : ∀ x : Pos,∀ k : Phase,Differentiable ℝ (fun v : Pos=>U (x,v) k))
    (hpm : Measurable (Function.uncurry p)) (hUm : Measurable (Function.uncurry U))
    (hDpm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2))
    (hDUm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>U (q.1.1,v) q.2) q.1.2))
    {P₀ M P R : ℝ} (hP₀ : 0≤P₀) (hM : 0≤M) (hP : 0≤P) (hR : 0≤R)
    (hpb : ∀ i j,|p i j|≤P₀) (hUb : ∀ i k,‖U i k‖≤M)
    (hDpb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤P₀)
    (hDUb : ∀ i k : Phase,‖fderiv ℝ (fun v : Pos=>U (i.1,v) k) i.2‖≤M)
    (hprow : ∀ i,∫ j,p i j^2 ∂(vlasovMeasure f s)≤P^2)
    (hWrow : ∀ k,∫ i,|midVelocityTransfer f s (fun z=>U z k) i| ∂(vlasovMeasure f s)≤R) :
      let V (i j k : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2 (U i k)
      let μ := vlasovMeasure f s
      (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤(R*P)^2 := by
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := L.prob
  let V (i j k : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2 (U i k)
  let W (i k : Phase) := midVelocityTransfer f s (fun z=>U z k) i
  let C := 3*(K+1)
  have hC : 0 ≤ C := by have := L.nonneg; unfold C; positivity
  have HC := cut_nine_velocity_transfer_bound L
  have hWm : Measurable (Function.uncurry W) := cut_nine_velocity_transfer_measurable L U hUm hDUm
  have hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) := by
    have hmap1 : Measurable (fun q : Phase×Phase×Phase=>(q.1,q.2.1)) := measurable_fst.prodMk measurable_snd.fst
    have hmap2 : Measurable (fun q : Phase×Phase×Phase=>(q.1,q.2.2)) := measurable_fst.prodMk measurable_snd.snd
    have H : Continuous (fun q : (Pos→L[ℝ] ℝ)×Pos=>q.1 q.2) := continuous_fst.clm_apply continuous_snd
    exact H.measurable.comp ((hDpm.comp hmap1).prodMk (hUm.comp hmap2))
  have hWb (i k : Phase) : |W i k|≤2*C*M :=
    (HC (fun z=>U z k) i).trans ((mul_le_mul_of_nonneg_left (add_le_add (hUb i k) (hDUb i k)) hC).trans_eq (by ring))
  have hVb (i j k : Phase) : |V i j k|≤P₀*M := by
    rw [←Real.norm_eq_abs]
    exact ((fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2).le_opNorm (U i k)).trans
      (mul_le_mul (hDpb i j) (hUb i k) (norm_nonneg _) hP₀)
  have hIBP (j k : Phase) : midProjI μ V j k=∫ i,W i k*p i j ∂μ := by
    exact cut_nine_bounded_vector_ibp L (fun i=>p i j) (fun i=>U i k)
      (fun x=>hp x j) (fun x=>hU x k)
      (hpm.comp (measurable_id.prodMk measurable_const)) (hUm.comp (measurable_id.prodMk measurable_const))
      (hDpm.comp (measurable_id.prodMk measurable_const)) (hDUm.comp (measurable_id.prodMk measurable_const))
      hP₀ hM (fun i=>by rw [Real.norm_eq_abs]; exact hpb i j) (fun i=>hUb i k) (fun i=>hDpb i j) (fun i=>hDUb i k)
  exact mid_i_projection_of_ibp p W V hpm hWm hVm hP₀ (by positivity : 0≤2*C*M) (by positivity : 0≤P₀*M) hP hR hpb hWb hVb hprow hWrow hIBP

end RieszChaos.ProofsB
