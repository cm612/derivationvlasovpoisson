module
public import RieszChaos.ProofsB.Cut.NineBounded

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped InnerProductSpace BigOperators

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
theorem cut_mix_complement_N7_linear_ibp {f : ℝ→Phase→ℝ} {s K₀ : ℝ} (L : cut_nine_slice f s K₀)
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
  have H := cut_nine_bounded_vector_ibp L p U hp hU hpm hUm hDpm hDUm (mul_nonneg hB hE) hC hpb hUb hDpb hDUb
  simp_rw [hder,ContinuousLinearMap.comp_apply,innerSL_apply_apply] at H
  have he (i : Phase) : ⟪F i,fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2 (U i)⟫_ℝ=⟪fderiv ℝ (fun v : Pos=>g (i.1,v)) i.2 (U i),F i⟫_ℝ := real_inner_comm _ _
  simp_rw [he] at H
  exact H

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
theorem cut_mix_complement_N7_j_ibp {f : ℝ→Phase→ℝ} {s K₀ : ℝ} (L : cut_nine_slice f s K₀)
    (p : Phase→ℝ) (F : Phase→Pos)
    (hp : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>p (x,v)))
    (hF : ∀ x v w : Pos,F (x,v)=F (x,w))
    (hpm : Measurable p) (hFm : Measurable F)
    (hDpm : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2))
    {B E : ℝ} (hB : 0≤B) (hE : 0≤E)
    (hpb : ∀ z,‖p z‖≤B) (hDpb : ∀ z : Phase,‖fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2‖≤B)
    (hFb : ∀ z,‖F z‖≤E) :
    (∫ j,fderiv ℝ (fun v : Pos=>p (j.1,v)) j.2 (F j) ∂(vlasovMeasure f s))=
      ∫ j,-p j*⟪velocityScore f s j,F j⟫_ℝ ∂(vlasovMeasure f s) := by
  have he (x : Pos) : (fun v : Pos=>F (x,v))=fun _=>F (x,0) := funext (fun v=>hF x v 0)
  have hFd (x : Pos) : Differentiable ℝ (fun v : Pos=>F (x,v)) := by rw [he]; exact differentiable_const _
  have hD (j : Phase) : fderiv ℝ (fun v : Pos=>F (j.1,v)) j.2=0 := by rw [he]; simp
  have hDFm : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>F (z.1,v)) z.2) := by simp_rw [hD]; exact measurable_const
  have H := cut_nine_bounded_vector_ibp L p F hp hFd hpm hFm hDpm hDFm hB hE hpb hFb hDpb (fun j=>by rw [hD,norm_zero]; exact hE)
  have hW (j : Phase) : midVelocityTransfer f s F j= -⟪velocityScore f s j,F j⟫_ℝ := by
    simp [midVelocityTransfer,hD,midVelocityBasis.sum_inner_mul_inner]
  simp_rw [hW] at H
  exact H.trans (integral_congr_ae (ae_of_all _ fun j=>by ring))

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 600000 in
theorem cut_mix_complement_N7_j_diff_ibp {f : ℝ→Phase→ℝ} {s K₀ : ℝ} (L : cut_nine_slice f s K₀)
    (i : Phase) (t : Pos) (F : Phase→Phase→Pos)
    (hFm : Measurable (Function.uncurry F))
    (hFv : ∀ x v w : Pos,∀ m,F (x,v) m=F (x,w) m)
    (p : Phase→Phase→ℝ) (hpm : Measurable (Function.uncurry p))
    (hpd2 : ∀ x : Pos,∀ i,Differentiable ℝ (fun v : Pos=>p i (x,v)))
    (hDm2 : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p q.1 (q.2.1,v)) q.2.2))
    {B K E : ℝ} (hB : 0≤B) (hK : 0≤K) (hE : 0≤E)
    (hpb : ∀ i j,|p i j|≤B)
    (hDb2 : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2‖≤K)
    (hFb : ∀ j m,‖F j m‖≤E) (m : Phase) :
    (∫ j,(fderiv ℝ (fun v : Pos=>p (i.1,i.2+t) (j.1,v)) j.2-
        fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2) (F j m) ∂(vlasovMeasure f s))=
      ∫ j,-(p (i.1,i.2+t) j-p i j)*⟪velocityScore f s j,F j m⟫_ℝ ∂(vlasovMeasure f s) := by
  let q (j : Phase) := p (i.1,i.2+t) j-p i j
  have hqd (x : Pos) : Differentiable ℝ (fun v : Pos=>q (x,v)) := (hpd2 x (i.1,i.2+t)).sub (hpd2 x i)
  have hDq (j : Phase) : fderiv ℝ (fun v : Pos=>q (j.1,v)) j.2=
      fderiv ℝ (fun v : Pos=>p (i.1,i.2+t) (j.1,v)) j.2-fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2 :=
    (hpd2 j.1 (i.1,i.2+t) j.2).hasFDerivAt.sub (hpd2 j.1 i j.2).hasFDerivAt |>.fderiv
  have hmap1 : Measurable (fun j : Phase=>((i.1,i.2+t),j)) := measurable_const.prodMk measurable_id
  have hmap0 : Measurable (fun j : Phase=>(i,j)) := measurable_const.prodMk measurable_id
  have hqm : Measurable q := (hpm.comp hmap1).sub (hpm.comp hmap0)
  have hDqm : Measurable (fun j : Phase=>fderiv ℝ (fun v : Pos=>q (j.1,v)) j.2) := by
    simp_rw [hDq]
    exact (hDm2.comp hmap1).sub (hDm2.comp hmap0)
  have hqb (j : Phase) : ‖q j‖≤2*(B+K) := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hpb (i.1,i.2+t) j,hpb i j])
  have hDqb (j : Phase) : ‖fderiv ℝ (fun v : Pos=>q (j.1,v)) j.2‖≤2*(B+K) := by
    rw [hDq]
    exact (norm_sub_le _ _).trans (by linarith [hDb2 (i.1,i.2+t) j,hDb2 i j])
  have hm : Measurable (fun j : Phase=>F j m) := by
    have hmap : Measurable (fun j : Phase=>(j,m)) := measurable_id.prodMk measurable_const
    change Measurable (Function.uncurry F ∘ (fun j : Phase=>(j,m)))
    exact hFm.comp hmap
  have H := cut_mix_complement_N7_j_ibp L q (fun j=>F j m) hqd (fun x v w=>hFv x v w m) hqm hm hDqm (by positivity : 0≤2*(B+K)) hE
      hqb hDqb (fun j=>hFb j m)
  simp_rw [hDq] at H
  exact H

end RieszChaos.ProofsB
