module
public import RieszChaos.ProofsB.Mid.MidBoundedVectorIBP
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
/-- Exact velocity IBP for the N7 linear term. The physical outer
force is independent of the differentiated velocity: integrate the
vector g against the force before transferring the A derivative. -/
theorem mid_N7_linear_ibp {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hb : BaseProfile α T f) (hf : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s∈profileTimeInterval T)
    (g U F : Phase→Pos) (hg : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>g (x,v)))
    (hU : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>U (x,v)))
    (hF : ∀ x v w : Pos,F (x,v)=F (x,w))
    (hgm : Measurable g) (hUm : Measurable U) (hFm : Measurable F)
    (hDgm : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>g (z.1,v)) z.2))
    (hDUm : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2))
    {B C E : ℝ} (hB : 0≤B) (hC : 0≤C) (hE : 0≤E)
    (hgb : ∀ z,‖g z‖≤B) (hDgb : ∀ z : Phase,‖fderiv ℝ (fun v : Pos=>g (z.1,v)) z.2‖≤B)
    (hUb : ∀ z,‖U z‖≤C) (hDUb : ∀ z : Phase,‖fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2‖≤C)
    (hFb : ∀ z,‖F z‖≤E) :
    (∫ i,⟪fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2 (U i),F i⟫_ℝ ∂(vlasovMeasure f s))=
      ∫ i,midVelocityTransfer f s U i*⟪g i,F i⟫_ℝ ∂(vlasovMeasure f s) := by
  let p (i : Phase) := ⟪g i,F i⟫_ℝ
  have hp (x : Pos) : Differentiable ℝ (fun v : Pos=>p (x,v)) := by
    have he : (fun v : Pos=>p (x,v))=fun v=>(innerSL ℝ (F (x,0))) (g (x,v)) := by
      funext v
      rw [innerSL_apply_apply,real_inner_comm]
      unfold p; rw [hF x v 0]
    rw [he]
    exact (innerSL ℝ (F (x,0))).differentiable.comp (hg x)
  have hder (z : Phase) : fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 =
      (innerSL ℝ (F z)).comp (fderiv ℝ (fun v : Pos=>g (z.1,v)) z.2) := by
    have he : (fun v : Pos=>p (z.1,v))=fun v=>(innerSL ℝ (F z)) (g (z.1,v)) := by
      funext v
      rw [innerSL_apply_apply,real_inner_comm]
      unfold p; rw [hF z.1 v z.2]
    rw [he]
    exact ((innerSL ℝ (F z)).hasFDerivAt.comp z.2 (hg z.1 z.2).hasFDerivAt).fderiv
  have hpm : Measurable p := hgm.inner hFm
  have hDpm : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2) := by
    simp_rw [hder]
    have h1 : Measurable (fun z=>innerSL ℝ (F z)) := (innerSL ℝ).continuous.measurable.comp hFm
    have hc : Continuous (fun q : (Pos→L[ℝ] ℝ)×(Pos→L[ℝ] Pos)=>q.1.comp q.2) := (ContinuousLinearMap.compL ℝ Pos Pos ℝ).continuous₂
    exact hc.measurable.comp (h1.prodMk hDgm)
  have hpb (z : Phase) : ‖p z‖≤B*E := (norm_inner_le_norm _ _).trans (mul_le_mul (hgb z) (hFb z) (norm_nonneg _) hB)
  have hDpb (z : Phase) : ‖fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2‖≤B*E := by
    rw [hder]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact (mul_le_mul (hFb z) (hDgb z) (norm_nonneg _) hE).trans_eq (by ring)
  have H := mid_bounded_vector_ibp hb hf hs p U hp hU hpm hUm hDpm hDUm (mul_nonneg hB hE) hC hpb hUb hDpb hDUb
  simp_rw [hder,ContinuousLinearMap.comp_apply,innerSL_apply_apply] at H
  have he (i : Phase) : ⟪F i,fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2 (U i)⟫_ℝ=⟪fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2 (U i),F i⟫_ℝ := real_inner_comm _ _
  simp_rw [he] at H
  exact H
end RieszChaos.ProofsB
