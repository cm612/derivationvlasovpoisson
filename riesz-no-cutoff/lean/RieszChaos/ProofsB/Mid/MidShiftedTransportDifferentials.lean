module
public import RieszChaos.ProofsB.Mid.MidShiftedTransportBalance
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- Differential-level relation of the true and free velocity fields.
This permits the physical free derivative and partial velocity
differentials to be supplied separately, without assuming a
transport estimate for the shifted correction. -/
theorem mid_shifted_transport_differentials
    (P Pp : (ℝ×Phase×Phase)→L[ℝ]ℝ) (J : (ℝ×Phase×Phase)→L[ℝ]Pos)
    (a : ℝ) (vi vj vk Ei Ej Ek Δi Δj Δk t U R : Pos)
    (hJ : J (1,(vi,Ei),(vk,Ek))=U-R) :
    let F := P (1,(vi,Ei),(vj,Ej))
    let Fp := Pp (1,(vi+t,Ei),(vj,Ej))
    let DA := J (0,(0,Δi),(0,Δk))
    let Ader := J (1,(vi,Ei+Δi),(vk,Ek+Δk))
    Pp (1,(vi,Ei+Δi+a•Ader),(vj,Ej+Δj))-P (1,(vi,Ei+Δi),(vj,Ej+Δj))+
      a*P (0,(0,R),0) =
    Fp-F-Pp (0,(t,0),0)+a*Pp (0,(0,U+DA),0)+
      (Pp-P) (0,(0,Δi-a•R),0)+(Pp-P) (0,0,(0,Δj)) := by
  intro F Fp DA Ader
  have hAder : Ader=U-R+DA := by
    have he : ((1:ℝ),(vi,Ei+Δi),(vk,Ek+Δk))=(1,(vi,Ei),(vk,Ek))+(0,(0,Δi),(0,Δk)) := by ext <;> simp <;> ring
    unfold Ader DA
    rw [he,map_add,hJ]
  let gx : Pos→L[ℝ]ℝ := Pp.comp ((ContinuousLinearMap.inr ℝ ℝ (Phase×Phase)).comp ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos)))
  let g : Pos→L[ℝ]ℝ := P.comp ((ContinuousLinearMap.inr ℝ ℝ (Phase×Phase)).comp ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)))
  let gp : Pos→L[ℝ]ℝ := Pp.comp ((ContinuousLinearMap.inr ℝ ℝ (Phase×Phase)).comp ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)))
  let gt : Pos→L[ℝ]ℝ := P.comp ((ContinuousLinearMap.inr ℝ ℝ (Phase×Phase)).comp ((ContinuousLinearMap.inr ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)))
  let gtp : Pos→L[ℝ]ℝ := Pp.comp ((ContinuousLinearMap.inr ℝ ℝ (Phase×Phase)).comp ((ContinuousLinearMap.inr ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)))
  have he₀ : ((1:ℝ),(vi,Ei+Δi),(vj,Ej+Δj)) = (1,(vi,Ei),(vj,Ej))+(0,(0,Δi),0)+(0,0,(0,Δj)) := by ext <;> simp <;> ring
  have he₁ : ((1:ℝ),(vi,Ei+Δi+a•Ader),(vj,Ej+Δj)) =
      (1,(vi+t,Ei),(vj,Ej))-(0,(t,0),0)+(0,(0,Δi+a•Ader),0)+(0,0,(0,Δj)) := by ext <;> simp <;> ring
  rw [he₀,he₁]
  simp only [map_add,map_sub]
  rw [hAder]
  have heP (w : Pos) : (Pp-P) (0,(0,w),0)=(gp-g) w := rfl
  have heT (w : Pos) : (Pp-P) (0,0,(0,w))=(gtp-gt) w := rfl
  rw [heP,heT]
  change Fp-gx t+gp (Δi+a•(U-R+DA))+gtp Δj-(F+g Δi+gt Δj)+a*g R =
    Fp-F-gx t+a*gp (U+DA)+(gp-g) (Δi-a•R)+(gtp-gt) Δj
  linarith only [mid_shifted_transport_balance a Fp F gx g gp gt gtp t U R DA Δi Δj]
end RieszChaos.ProofsB
