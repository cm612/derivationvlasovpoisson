module
public import RieszChaos.ProofsB.Cut.SymRegPrimitive
public import RieszChaos.ProofsB.Cut.SymRegAnnulus
public import RieszChaos.ProofsB.Cut.CoulMixtureMidpoint
public import RieszChaos.ProofsB.Cut.MixShiftPart
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000 in
theorem cut_sym_e2_raw_eq (D : CutTrial) (R₀ : ℕ → ℝ) (h : cut_sym_data D R₀)
    {N : ℕ} (sc : MidScales) (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc 0 D.T) (X : Config N) (hX : IsCollisionFree X) :
    cut_sym_e2_raw D R₀ sc s X = ∑ m : Fin 11, cut_sym_part D R₀ sc s m X := by
  obtain ⟨hr,hh,_,hc,hcB,hν,hL,hL1⟩ := hsc
  let l := sc.h N
  let r := sc.r N
  let c := sc.c N
  let B := sc.B N
  let ν := sc.nu N
  let L := sc.L N
  let T := D.T
  let f := D.g
  let Φ := D.flow.Φ
  let χ := D.χ
  let S := D.S N
  let β := cut_sym_Q D R₀ N r
  let q := cut_sym_p D R₀ N r l
  let p (t : ℝ) := q (micClamp T t)
  let A := midAClamped 2 T χ c B ν L f Φ
  let F := micTriDrift T l β Φ s
  let U (i k : Phase) := L⁻¹•n2LU 2 f χ B c ν L s Φ i k
  let R := centredKernel 2 f χ B c ν Φ s s
  have hs' : s∈profileTimeInterval T := profileTimeInterval_subset hs
  have hS : IsRieszParticleFlow 2 S := by
    change IsRieszParticleFlow 2 (D.S N)
    simpa only [h.alpha] using D.hS N
  have hframe := h.frame
  have hα : (1:ℝ)<2 := by norm_num
  have hp := cut_sym_p_smooth D R₀ h N hr l
  have hA := cut_sym_A_smooth D R₀ h hc hcB hν L
  have hβ := cut_sym_Q_continuousOn D R₀ h N hr
  have hpc : ContDiffOn ℝ 1 (fun q : ℝ×Phase×Phase=>p q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase×Phase))) := by
    apply hp.contDiffOn.congr
    intro q hq
    unfold p
    rw [micClamp_of_mem hq.1]
  have hpd (i j : Phase) := hpc.differentiableOn one_ne_zero (s,i,j) ⟨hs',mem_univ _⟩
  have hAd (i k : Phase) := hA.differentiableOn one_ne_zero (s,i,k) ⟨hs',mem_univ _⟩
  have hpF (i j : Phase) : HasDerivWithinAt (fun t=>p t (Φ t s i) (Φ t s j)) (F i j) (Icc 0 T) s := by
    have H := mic_tri_hasDerivWithinAt D.hT hframe hh hβ hs' i j
    have H' := H.mono (show Icc (0:ℝ) T⊆profileTimeInterval T from fun t ht=>⟨ht.1,by linarith [ht.2]⟩)
    have he (t : ℝ) (ht : t∈Icc 0 T) : p t (Φ t s i) (Φ t s j)=micTriKernel T l β Φ t (Φ t s i) (Φ t s j) := by
      change micTriKernel T l β Φ (micClamp T t) (Φ t s i) (Φ t s j)=_
      rw [micClamp_of_mem (show t∈profileTimeInterval T from ⟨ht.1,by linarith [ht.2]⟩)]
    exact H'.congr he (he s hs)
  have hAF (i k : Phase) : HasDerivWithinAt (fun t=>A t (Φ t s i) (Φ t s k)) (U i k-R i k) (Icc 0 T) s := by
    have H := mid_N2_free_drift hα D.hT h.base hframe D.hχ hc hcB hν hL hL1 hs i k
    have he (t : ℝ) (ht : t∈Icc 0 T) : A t (Φ t s i) (Φ t s k)=n2A 2 f χ B c ν L t Φ (Φ t s i) (Φ t s k) :=
      mid_A_clamped_eq_N2 hα h.base hframe D.hχ hc hcB hν hL hL1 ht _ _
    exact H.congr he (he s hs)
  let V := midShiftedResidualDensity 2 f s (p s) (A s) F U R X
  let W (i j k : Fin N) := fderiv ℝ (fun v : Pos=>p s ((X i).1,v) (X j)) (X i).2 (R (X i) (X k))
  have H (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      HasDerivWithinAt (fun r=>
        p r ((S (r-s) X i).1,(S (r-s) X i).2+(N:ℝ)⁻¹•A r (S (r-s) X i) (S (r-s) X k)) (S (r-s) X j)-
        p r (S (r-s) X i) (S (r-s) X j)) (V i j k-(N:ℝ)⁻¹*W i j k) (profileTimeInterval T) s :=
    mid_shifted_triple_transport D.hT hframe hS hs X hX p A F U R hpd hAd hpF hAF i j k
  have HT := mid_raw_correction_sum_derivative D.hT S p A hs' X (fun i j k=>V i j k-(N:ℝ)⁻¹*W i j k) H
  have heq : cut_sym_e2_raw D R₀ sc s X =
      (N:ℝ)⁻¹*midTripleSum V := by
    unfold cut_sym_e2_raw cut_sym_raw_Z cut_sym_raw_W
    change particleTransportDerivative T S (midRawCorrection p A) s X -
      (-midRetainedTerm (q s) R X) = _
    rw [HT,sub_neg_eq_add]
    have heps : p s = q s := by unfold p; rw [micClamp_of_mem hs']
    rw [←heps]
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
  rw [heq]
  have hAs : A s = n2A 2 f χ B c ν L s Φ :=
    funext fun z => funext fun w => mid_A_clamped_eq_N2 hα h.base hframe D.hχ hc hcB hν hL hL1 hs z w
  have heps : p s = q s := by unfold p; rw [micClamp_of_mem hs']
  unfold V
  rw [hAs,heps]
  exact cut_shifted_sum_parts hframe hc hcB hs' (q s) _ F U X

theorem cut_sym_e2_raw_ae (D : CutTrial) (R₀ : ℕ → ℝ) (h : cut_sym_data D R₀)
    {N : ℕ} (sc : MidScales) (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc 0 D.T) :
    cut_sym_e2_raw D R₀ sc s =ᵐ[productLaw D.g s N]
      (fun X => ∑ m : Fin 11, cut_sym_part D R₀ sc s m X) := by
  have hf := cut_coul_ae_collisionFree ((h.base.schwartz.contDiff s
    (profileTimeInterval_subset hs)).continuous.measurable) N
  exact hf.mono fun X hX => cut_sym_e2_raw_eq D R₀ h sc hsc hs X hX

end RieszChaos.ProofsB
