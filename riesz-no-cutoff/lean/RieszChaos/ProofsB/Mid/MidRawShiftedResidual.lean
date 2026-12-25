module
public import RieszChaos.ProofsB.Mid.MidShiftedTripleTransport
public import RieszChaos.ProofsB.Mid.MidRawCorrectionSumDerivative
public import RieszChaos.ProofsB.Mid.MidRawCorrectionActualReg
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
/-- The actual retained triple contribution to D_N P+β is T in the
paper (the raw certificate uses W=-T). -/
noncomputable def midRetainedTerm {N : ℕ} (p : Phase→Phase→ℝ) (R : Phase→Phase→Pos) (Z : Config N) : ℝ :=
  ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>fderiv ℝ (fun v : Pos=>p ((Z i).1,v) (Z j)) (Z i).2 (R (Z i) (Z k)))
/-- The exact residual density of the shifted triple, after the
retained annular cancellation. -/
noncomputable def midShiftedResidualDensity {N : ℕ} (α : ℝ) (f : ℝ→Phase→ℝ) (s : ℝ)
    (p : Phase→Phase→ℝ) (A : Phase→Phase→Pos) (F : Phase→Phase→ℝ) (U R : Phase→Phase→Pos)
    (Z : Config N) (i j k : Fin N) : ℝ :=
  let a := (N:ℝ)⁻¹
  let t := a•A (Z i) (Z k)
  let ip := ((Z i).1,(Z i).2+t)
  let Δ (m : Fin N) := rieszAcceleration α Z m-rieszField α f s (position (Z m))
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let gt (i j : Phase) := fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2
  let DA := fderiv ℝ (fun v : Pos=>A ((Z i).1,v) (Z k)) (Z i).2 (Δ i)+
    fderiv ℝ (fun v : Pos=>A (Z i) ((Z k).1,v)) (Z k).2 (Δ k)
  F ip (Z j)-F (Z i) (Z j)-fderiv ℝ (fun x : Pos=>p (x,ip.2) (Z j)) ip.1 t+
      a*g ip (Z j) (U (Z i) (Z k)+DA)+(g ip (Z j)-g (Z i) (Z j)) (Δ i-a•R (Z i) (Z k))+
      (gt ip (Z j)-gt (Z i) (Z j)) (Δ j)

/-- Full actual transport identity D_N Z+T of the manuscript, with
both clamped kernels globally defined and NO differentiability
hypothesis beyond the frozen profile and frame. -/
theorem mid_raw_shifted_residual {α T h r c B ν L : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) (hL : 0<L) (hL1 : L≤1)
    (hr : 0<r) (hh : 0<h) {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {s : ℝ} (hs : s∈Icc 0 T) (X : Config N) (hX : IsCollisionFree X) :
    let p (t : ℝ) := shlP T h α χ r f Φ (micClamp T t)
    let A := midAClamped α T χ c B ν L f Φ
    let F := micTriDrift T h (shellSymmetrisedKernel α χ r f) Φ s
    let U (i k : Phase) := L⁻¹•n2LU α f χ B c ν L s Φ i k
    let R := centredKernel α f χ B c ν Φ s s
    particleTransportDerivative T S (midRawCorrection p A) s X+midRetainedTerm (p s) R X =
      (N:ℝ)⁻¹*midTripleSum (midShiftedResidualDensity α f s (p s) (A s) F U R X) := by
  intro p A F U R
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hp := mid_primitive_joint_reg hα hb hframe hχ hr hh
  have hA := mid_A_clamped_joint_reg hα hb hframe hχ hc hcB hν hL
  have hpc : ContDiffOn ℝ 1 (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) := by
    apply hp.congr
    intro q hq
    unfold p
    rw [micClamp_of_mem hq.1]
  have hpd (i j : Phase) := hpc.differentiableOn one_ne_zero (s,i,j) ⟨hs',mem_univ _⟩
  have hAd (i k : Phase) := hA.differentiableOn one_ne_zero (s,i,k) ⟨hs',mem_univ _⟩
  have hpF (i j : Phase) : HasDerivWithinAt (fun t=>p t (Φ t s i) (Φ t s j)) (F i j) (Icc 0 T) s := by
    have H := mic_tri_hasDerivWithinAt hb.hT hframe hh (msh_shell_continuousOn hα hb hχ hr) hs' i j
    have H' := H.mono (show Icc (0:ℝ) T⊆profileTimeInterval T from fun t ht=>⟨ht.1,by linarith [ht.2]⟩)
    have he (t : ℝ) (ht : t∈Icc 0 T) : p t (Φ t s i) (Φ t s j)=micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ t (Φ t s i) (Φ t s j) := by
      change micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ (micClamp T t) (Φ t s i) (Φ t s j)=_
      rw [micClamp_of_mem (show t∈profileTimeInterval T from ⟨ht.1,by linarith [ht.2]⟩)]
    exact H'.congr he (he s hs)
  have hAF (i k : Phase) : HasDerivWithinAt (fun t=>A t (Φ t s i) (Φ t s k)) (U i k-R i k) (Icc 0 T) s := by
    have H := mid_N2_free_drift hα.1 hb.hT hb hframe hχ hc hcB hν hL hL1 hs i k
    have he (t : ℝ) (ht : t∈Icc 0 T) : A t (Φ t s i) (Φ t s k)=n2A α f χ B c ν L t Φ (Φ t s i) (Φ t s k) :=
      mid_A_clamped_eq_N2 hα.1 hb hframe hχ hc hcB hν hL hL1 ht _ _
    exact H.congr he (he s hs)
  let V := midShiftedResidualDensity α f s (p s) (A s) F U R X
  let W (i j k : Fin N) := fderiv ℝ (fun v : Pos=>p s ((X i).1,v) (X j)) (X i).2 (R (X i) (X k))
  have H (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      HasDerivWithinAt (fun r=>
        p r ((S (r-s) X i).1,(S (r-s) X i).2+(N:ℝ)⁻¹•A r (S (r-s) X i) (S (r-s) X k)) (S (r-s) X j)-
        p r (S (r-s) X i) (S (r-s) X j)) (V i j k-(N:ℝ)⁻¹*W i j k) (profileTimeInterval T) s :=
    mid_shifted_triple_transport hb.hT hframe hS hs X hX p A F U R hpd hAd hpF hAF i j k
  have HT := mid_raw_correction_sum_derivative hb.hT S p A hs' X (fun i j k=>V i j k-(N:ℝ)⁻¹*W i j k) H
  rw [HT]
  unfold midRetainedTerm
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>V i j k-(N:ℝ)⁻¹*W i j k)+((N:ℝ)^2)⁻¹*midTripleSum W=(N:ℝ)⁻¹*midTripleSum V
  have he : midTripleSum (fun i j k=>V i j k-(N:ℝ)⁻¹*W i j k)=midTripleSum V-(N:ℝ)⁻¹*midTripleSum W := by
    rw [←mid_triple_sum_scale W ((N:ℝ)⁻¹)]
    unfold midTripleSum
    simp_rw [←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>?_)))
    split_ifs <;> simp
  rw [he]
  ring
end RieszChaos.ProofsB
