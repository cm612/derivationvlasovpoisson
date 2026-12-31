module
public import RieszChaos.ProofsB.Cut.NineSlice

public import RieszChaos.ProofsB.Mid.MidVectorVelocityIBP

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Finset
open scoped InnerProduct InnerProductSpace
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 750000 in
theorem cut_nine_vector_velocity_ibp {f : ℝ→Phase→ℝ} {s K : ℝ} (L : cut_nine_slice f s K)
    (p : Phase→ℝ) (U : Phase→Pos)
    (hp : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>p (x,v)))
    (hU : ∀ x : Pos,Differentiable ℝ (fun v : Pos=>U (x,v)))
    (h1 : ∀ j : Fin 3,Integrable (fun z : Phase=>⟪midVelocityBasis j,U z⟫_ℝ *
      fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 (midVelocityBasis j)) (vlasovMeasure f s))
    (h2 : ∀ j : Fin 3,Integrable (fun z : Phase=>p z*
      (⟪velocityScore f s z,midVelocityBasis j⟫_ℝ * ⟪midVelocityBasis j,U z⟫_ℝ +
       ⟪midVelocityBasis j,fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 (midVelocityBasis j)⟫_ℝ)) (vlasovMeasure f s))
    (h3 : ∀ j : Fin 3,Integrable (fun z : Phase=>⟪midVelocityBasis j,U z⟫_ℝ * p z) (vlasovMeasure f s)) :
    (∫ z : Phase,fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 (U z) ∂(vlasovMeasure f s)) =
      ∫ z : Phase,midVelocityTransfer f s U z*p z ∂(vlasovMeasure f s) := by
  let μ := vlasovMeasure f s
  let e := midVelocityBasis
  let A (j : Fin 3) (z : Phase) := ⟪e j,U z⟫_ℝ * fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 (e j)
  let B (j : Fin 3) (z : Phase) := p z*(⟪velocityScore f s z,e j⟫_ℝ * ⟪e j,U z⟫_ℝ +
    ⟪e j,fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 (e j)⟫_ℝ)
  have hIBP (j : Fin 3) : (∫ z,A j z ∂μ)= -(∫ z,B j z ∂μ) := by
    let V (z : Phase) := ⟪e j,U z⟫_ℝ
    let l : Pos→L[ℝ] ℝ := innerSL ℝ (e j)
    have hv (x : Pos) : Differentiable ℝ (fun v : Pos=>V (x,v)) := l.differentiable.comp (hU x)
    have he (z : Phase) : fderiv ℝ (fun v : Pos=>V (z.1,v)) z.2 (e j)=
        ⟪e j,fderiv ℝ (fun v : Pos=>U (z.1,v)) z.2 (e j)⟫_ℝ := by
      have H := (l.hasFDerivAt.comp z.2 (hU z.1 z.2).hasFDerivAt).fderiv
      change fderiv ℝ (fun v : Pos=>V (z.1,v)) z.2 = _ at H
      rw [H]
      rfl
    have hi := cut_nine_velocity_slice_ibp L p V (e j) hp hv (h1 j) (by simp_rw [he]; exact h2 j) (h3 j)
    simp_rw [he] at hi
    exact hi
  have hA (z : Phase) : fderiv ℝ (fun v : Pos=>p (z.1,v)) z.2 (U z)=∑ j,A j z := by
    nth_rw 1 [←e.sum_repr' (U z)]
    simp [A,map_sum,smul_eq_mul]
  have hB (z : Phase) : midVelocityTransfer f s U z*p z= -(∑ j,B j z) := by
    unfold midVelocityTransfer B
    rw [neg_mul,Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun j _=>?_ )
    exact mul_comm _ _
  simp_rw [hA,hB]
  rw [integral_neg,integral_finsetSum _ (fun j _=>h1 j),integral_finsetSum _ (fun j _=>h2 j),←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _=>hIBP j)

end RieszChaos.ProofsB
