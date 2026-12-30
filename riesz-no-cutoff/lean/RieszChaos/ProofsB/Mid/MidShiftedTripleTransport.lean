module
public import RieszChaos.ProofsB.Mid.MidJointDerivativePartials
public import RieszChaos.ProofsB.Mid.MidJointFreeDerivative
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 512
/-- Exact single-triple transport identity on the physical particle
path. The only inputs are joint differentiability and the previously
computed free drifts of p and A; there is no assumed residual bound. -/
theorem mid_shifted_triple_transport {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    {N : ℕ} {S : ℝ → Config N → Config N} (hT : 0<T) (hframe : IsVlasovFrame α T f Φ)
    (hS : IsRieszParticleFlow α S) {s : ℝ} (hs : s∈Icc 0 T) (Z : Config N) (hZ : IsCollisionFree Z)
    (p : ℝ→Phase→Phase→ℝ) (A : ℝ→Phase→Phase→Pos) (F : Phase→Phase→ℝ) (U R : Phase→Phase→Pos)
    (hp : ∀ i j, DifferentiableWithinAt ℝ (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) (s,i,j))
    (hA : ∀ i k, DifferentiableWithinAt ℝ (fun q : ℝ×Phase×Phase=>A q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) (s,i,k))
    (hpF : ∀ i j, HasDerivWithinAt (fun r=>p r (Φ r s i) (Φ r s j)) (F i j) (Icc 0 T) s)
    (hAF : ∀ i k, HasDerivWithinAt (fun r=>A r (Φ r s i) (Φ r s k)) (U i k-R i k) (Icc 0 T) s)
    (i j k : Fin N) :
    let a := (N:ℝ)⁻¹
    let t := a•A s (Z i) (Z k)
    let ip := ((Z i).1,(Z i).2+t)
    let Δ (m : Fin N) := rieszAcceleration α Z m-rieszField α f s (position (Z m))
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p s (i.1,v) j) i.2
    let gt (i j : Phase) := fderiv ℝ (fun v : Pos=>p s i (j.1,v)) j.2
    let DA := fderiv ℝ (fun v : Pos=>A s ((Z i).1,v) (Z k)) (Z i).2 (Δ i)+
      fderiv ℝ (fun v : Pos=>A s (Z i) ((Z k).1,v)) (Z k).2 (Δ k)
    HasDerivWithinAt (fun r=>
      p r ((S (r-s) Z i).1,(S (r-s) Z i).2+a•A r (S (r-s) Z i) (S (r-s) Z k)) (S (r-s) Z j)-
        p r (S (r-s) Z i) (S (r-s) Z j))
      (F ip (Z j)-F (Z i) (Z j)-fderiv ℝ (fun x : Pos=>p s (x,ip.2) (Z j)) ip.1 t+
      a*g ip (Z j) (U (Z i) (Z k)+DA)+(g ip (Z j)-g (Z i) (Z j)) (Δ i-a•R (Z i) (Z k))+
      (gt ip (Z j)-gt (Z i) (Z j)) (Δ j)-a*g (Z i) (Z j) (R (Z i) (Z k)))
      (profileTimeInterval T) s := by
  intro a t ip Δ g gt DA
  let I := profileTimeInterval T
  have hs' : s∈I := ⟨hs.1,by linarith [hs.2]⟩
  let P := fderivWithin ℝ (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) (I ×ˢ (univ : Set (Phase×Phase))) (s,Z i,Z j)
  let Pp := fderivWithin ℝ (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) (I ×ˢ (univ : Set (Phase×Phase))) (s,ip,Z j)
  let J := fderivWithin ℝ (fun q : ℝ×Phase×Phase=>A q.1 q.2.1 q.2.2) (I ×ˢ (univ : Set (Phase×Phase))) (s,Z i,Z k)
  have hP : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) P (I ×ˢ (univ : Set (Phase×Phase))) (s,Z i,Z j) := (hp _ _).hasFDerivWithinAt
  have hPp : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) Pp (I ×ˢ (univ : Set (Phase×Phase))) (s,ip,Z j) := (hp _ _).hasFDerivWithinAt
  have hJ : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>A q.1 q.2.1 q.2.2) J (I ×ˢ (univ : Set (Phase×Phase))) (s,Z i,Z k) := (hA _ _).hasFDerivWithinAt
  have hPf := mid_joint_free_derivative hT hframe p hs (Z i) (Z j) P hP _ (hpF _ _)
  have hPpf := mid_joint_free_derivative hT hframe p hs ip (Z j) Pp hPp _ (hpF _ _)
  have hJf := mid_joint_free_derivative hT hframe A hs (Z i) (Z k) J hJ _ (hAF _ _)
  obtain ⟨hg1,hgt1,_⟩ := mid_joint_derivative_partials p hs' (Z i) (Z j) P hP
  obtain ⟨hg2,hgt2,hgx2⟩ := mid_joint_derivative_partials p hs' ip (Z j) Pp hPp
  obtain ⟨hA1,hA2,_⟩ := mid_joint_derivative_partials A hs' (Z i) (Z k) J hJ
  have hDA : DA=J (0,(0,Δ i),(0,Δ k)) := by
    unfold DA
    rw [hA1,hA2,←map_add]
    congr 1
    ext <;> simp
  let x (m : Fin N) (r : ℝ) := S (r-s) Z m
  have hx0 (m : Fin N) : x m s=Z m := by unfold x; rw [sub_self,hS.zero]
  have hxd (m : Fin N) : HasDerivWithinAt (x m) ((Z m).2,rieszAcceleration α Z m) I s := by
    have hr : HasDerivAt (fun r : ℝ=>r-s) 1 s := (hasDerivAt_id s).sub_const s
    have H := (hS.deriv (s-s) Z hZ).scomp (h:=fun r : ℝ=>r-s) s hr
    simp only [one_smul] at H
    rw [sub_self,hS.zero] at H
    have HH := (ContinuousLinearMap.proj (R:=ℝ) m).hasFDerivAt.comp_hasDerivAt s H
    change HasDerivAt (fun r=>S (r-s) Z m) (rieszParticleField α Z m) s at HH
    exact HH.hasDerivWithinAt
  have hP' : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) P (I ×ˢ (univ : Set (Phase×Phase))) (s,x i s,x j s) := by rw [hx0,hx0]; exact hP
  have hJ' : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>A q.1 q.2.1 q.2.2) J (I ×ˢ (univ : Set (Phase×Phase))) (s,x i s,x k s) := by rw [hx0,hx0]; exact hJ
  have hPp' : HasFDerivWithinAt (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2) Pp (I ×ˢ (univ : Set (Phase×Phase))) (s,((x i s).1,(x i s).2+a•A s (x i s) (x k s)),x j s) := by
    simp_rw [hx0]
    exact hPp
  have H := mid_shifted_path_derivative hs' p A (x i) (x j) (x k) _ _ _ (hxd i) (hxd j) (hxd k) P Pp J hP' hJ' hPp'
  convert H using 1
  · -- exact differential algebra
    have hbal := mid_shifted_transport_differentials P Pp J a (Z i).2 (Z j).2 (Z k).2
      (rieszField α f s (position (Z i))) (rieszField α f s (position (Z j))) (rieszField α f s (position (Z k)))
      (Δ i) (Δ j) (Δ k) t (U (Z i) (Z k)) (R (Z i) (Z k)) hJf
    dsimp only at hbal
    have hsub (v : ℝ×Phase×Phase) : (Pp-P) v=Pp v-P v := rfl
    simp_rw [hsub,←hg1,←hg2,←hgt1,←hgt2,←hgx2,←hDA] at hbal
    have hgsub (v : Pos) : (g ip (Z j)-g (Z i) (Z j)) v=g ip (Z j) v-g (Z i) (Z j) v := rfl
    have hgtSub (v : Pos) : (gt ip (Z j)-gt (Z i) (Z j)) v=gt ip (Z j) v-gt (Z i) (Z j) v := rfl
    simp_rw [hgsub,hgtSub]
    -- Reduce the velocity field plus the discrepancy to the actual particle field.
    have he (m : Fin N) : rieszField α f s (position (Z m))+Δ m=rieszAcceleration α Z m := by unfold Δ; abel
    rw [he i,he j,he k] at hbal
    rw [show (Z i).2+t=ip.2 by rfl] at hbal
    -- use the free derivative equalities via the exact tuple fields
    change P (1,((Z i).2,rieszField α f s (position (Z i))),((Z j).2,rieszField α f s (position (Z j))))=F (Z i) (Z j) at hPf
    change Pp (1,(ip.2,rieszField α f s (position (Z i))),((Z j).2,rieszField α f s (position (Z j))))=F ip (Z j) at hPpf
    rw [hPf,hPpf] at hbal
    linarith only [hbal]
end RieszChaos.ProofsB
