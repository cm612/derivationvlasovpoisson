module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.FrameNearKernels
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped Interval

/-- Continuity of each reference array restricted to one step. -/
theorem frame_near_ref_cont {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (Z : ℝ→Config N) (ha : I.a∈Icc 0 E.T)
    (hsub : Icc I.a I.b⊆Icc 0 E.T) : ContinuousOn (I.ref E Z false) (Icc I.a I.b) := by
  apply continuousOn_pi.mpr
  intro i
  let g : ℝ→ℝ×ℝ×Phase := fun u=>(u,I.a,Z I.a i)
  have hg : Continuous g := continuous_id.prodMk (continuous_const.prodMk continuous_const)
  have hm : MapsTo g (Icc I.a I.b) (paddedWindow E.T pad ×ˢ (paddedWindow E.T pad ×ˢ (univ : Set Phase))) :=
    fun u hu=>⟨dns_stop_padded hE.data.toDensData (hsub hu),
      dns_stop_padded hE.data.toDensData ha,mem_univ _⟩
  exact hE.flow.joint_continuous.comp hg.continuousOn hm

/-- Actual reference work is exactly the sum of the mid and fine
reference works, for any common list. -/
theorem frame_near_work_split {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {N : ℕ} (hN : 2≤N)
    {Bs : ℕ→ℝ} {Kt : Pos→Pos} (hsm : IsSmoothed Bs (E.K N) (scRho N) Kt)
    (hε : 0<E.ε N) (hρ : 0<scRho N) (hερ : E.ε N≤scRho N)
    (hρτ : scRho N≤scTau N)
    (I : Step N) (Z z : ℝ→Config N) (S : Finset (Fin N))
    (hab : I.a≤I.b) (hsub : Icc I.a I.b⊆Icc 0 E.T) (hz : ContinuousOn z (Icc I.a I.b)) :
    I.work E (nearK E χ N) S z=I.work E (midK χ Kt N) S z+I.work E (fineK E Kt N) S z := by
  let Kn := nearK E χ N
  let Km := midK χ Kt N
  let Kf := fineK E Kt N
  have he : (fun x=>Kn x-Km x)=Kf := frame_near_kernel_identity hE hχ hsm hε hερ hρτ (hρ.trans_le hρτ)
  obtain ⟨hnc,hno,hnb⟩ := frame_stop_kernel_bounds E hE hχ N hN Kn (by simp [Kn])
  obtain ⟨hmc,hmo,M,hM,hmb⟩ := frame_near_mid_bounds hχ hsm hρ
  let B := max M (8*(N:ℝ)^2)
  have hB : 0≤B := hM.trans (le_max_left _ _)
  have hnb' (x : Pos) : ‖Kn x‖≤B := (hnb x).trans (le_max_right _ _)
  have hmb' (x : Pos) : ‖Km x‖≤B := (hmb x).trans (le_max_left _ _)
  have hfc : Continuous Kf := he ▸ hnc.sub hmc
  have hfo (x : Pos) : Kf (-x)= -Kf x := by
    rw [←he]
    change Kn (-x)-Km (-x)=-(Kn x-Km x)
    rw [hno,show Km (-x)= -Km x from hmo x]
    abel
  have hfb (x : Pos) : ‖Kf x‖≤2*B := by
    rw [←he]
    exact (norm_sub_le _ _).trans (by linarith [hnb' x,hmb' x])
  have hm := frame_near_list_score_cont hE.data hE.vel hmc hmo hmb' hsub S z hz
  have hf := frame_near_list_score_cont hE.data hE.vel hfc hfo hfb hsub S z hz
  have hi₁ : IntervalIntegrable (fun u=>charge N*pairSum S (centredS E.s E.f Km u) (z u)) volume I.a I.b :=
    hm.intervalIntegrable_of_Icc hab
  have hi₂ : IntervalIntegrable (fun u=>charge N*pairSum S (centredS E.s E.f Kf u) (z u)) volume I.a I.b :=
    hf.intervalIntegrable_of_Icc hab
  rw [Step.work_eq_vel, Step.work_eq_vel, Step.work_eq_vel]
  change (∫ u in I.a..I.b,charge N*pairSum S (centredS E.s E.f Kn u) (z u))=
    (∫ u in I.a..I.b,charge N*pairSum S (centredS E.s E.f Km u) (z u))+
    (∫ u in I.a..I.b,charge N*pairSum S (centredS E.s E.f Kf u) (z u))
  rw [←intervalIntegral.integral_add hi₁ hi₂]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u∈Icc I.a I.b := by simpa [uIcc_of_le hab] using hu
  have hc (w w' : Phase) : centredS E.s E.f Kf u w w'=
      centredS E.s E.f Kn u w w'-centredS E.s E.f Km u w w' := he ▸
        frame_near_centred_sub hE.data hE.vel hnc hmc hno hmo hB hnb' hmb' (hsub hu') w w'
  simp only [pairSum,hc,Finset.sum_sub_distrib]
  ring

end ChaosF.Proofs
