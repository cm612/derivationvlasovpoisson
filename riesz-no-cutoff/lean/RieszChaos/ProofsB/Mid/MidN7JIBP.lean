module
public import RieszChaos.ProofsB.Mid.MidBoundedVectorIBP
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 450000
/-- For a force depending on position alone, velocity IBP transfers
the derivative of the scalar observable solely to the score. -/
theorem mid_N7_j_ibp {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hb : BaseProfile α T f) (hf : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s∈profileTimeInterval T)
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
  have H := mid_bounded_vector_ibp hb hf hs p F hp hFd hpm hFm hDpm hDFm hB hE hpb hFb hDpb (fun j=>by rw [hD,norm_zero]; exact hE)
  have hW (j : Phase) : midVelocityTransfer f s F j= -⟪velocityScore f s j,F j⟫_ℝ := by
    unfold midVelocityTransfer
    have hz (a : Fin 3) : (fderiv ℝ (fun v : Pos=>F (j.1,v)) j.2) (midVelocityBasis a)=0 := by rw [hD]; rfl
    simp only [hz,inner_zero_right,add_zero]
    congr 1
    calc
      (∑ a : Fin 3,⟪velocityScore f s j,midVelocityBasis a⟫_ℝ*⟪midVelocityBasis a,F j⟫_ℝ) =
          ⟪velocityScore f s j,∑ a : Fin 3,⟪midVelocityBasis a,F j⟫_ℝ • midVelocityBasis a⟫_ℝ := by
            rw [inner_sum]
            apply Finset.sum_congr rfl
            intro a ha
            rw [real_inner_smul_right,mul_comm]
      _ = _ := by rw [midVelocityBasis.sum_repr']
  simp_rw [hW] at H
  exact H.trans (integral_congr_ae (ae_of_all _ fun j=>by ring))
end RieszChaos.ProofsB
