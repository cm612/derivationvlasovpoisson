module

public import RieszChaos.ProofsB.Cut.SubMixtureAnnulusAdapter
public import RieszChaos.ProofsB.Cut.SubMixturePrimitive
public import RieszChaos.ProofsB.Mid.MidPhysicalData

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.N2

set_option maxHeartbeats 730000 in
theorem cut_sub_mix_actual_A_drift (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {c B ν L s : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν)
    (hL : 0 < L) (hL₁ : L ≤ 1) (hs : s ∈ Icc 0 D.T) (z w : Phase) :
    HasDerivWithinAt (fun t =>
      midAClamped D.α D.T D.χ c B ν L (D.F N) D.flow.Φ t (D.flow.Φ t s z) (D.flow.Φ t s w))
      (L⁻¹ • n2LU D.α (D.F N) D.χ B c ν L s D.flow.Φ z w -
        centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ s s z w)
      (Icc 0 D.T) s := by
  have hs' := profileTimeInterval_subset hs
  have hG := cut_sub_mix_annulus_signal_cont D (cut_path_flow_all D) hm hN hc hcB hν s z w
  have H := cut_sub_mix_annulus_drift D N c B ν hL hs' z w hG
  have hR := cut_sub_mix_annulus_eq D hm hN hc hcB hν hs' hs' z w
  rw [D.frame.characteristics.identity s hs', D.frame.characteristics.identity s hs'] at hR
  have hU : n2LU D.α (D.F N) D.χ B c ν L s D.flow.Φ z w =
      ∫ u in (0:ℝ)..L, cut_sub_mix_annulus_signal D N c B ν s z w (s+u) := by
    unfold n2LU
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc (0:ℝ) L := by simpa only [uIcc_of_le hL.le] using hu
    have ht : s+u ∈ profileTimeInterval D.T :=
      ⟨add_nonneg hs.1 hu'.1,add_le_add hs.2 (hu'.2.trans hL₁)⟩
    dsimp only [cut_sub_mix_annulus_signal]
    rw [micClamp_of_mem ht]
    exact cut_sub_mix_annulus_eq D hm hN hc hcB hν ht hs' z w
  rw [hU,hR]
  exact H.mono profileTimeInterval_subset

set_option maxHeartbeats 695000 in
theorem cut_sub_mix_actual_shifted_transport (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 1 ≤ N) (sc : MidScales) (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (X : Config N) (hX : IsCollisionFree X) :
    let p := shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ s
    let A := midAClamped D.α D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) (D.F N) D.flow.Φ s
    let F := micTriDrift D.T (sc.h N) (shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N)) D.flow.Φ s
    let U (i k : Phase) := (sc.L N)⁻¹ • n2LU D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ i k
    let R := centredKernel D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s
    particleTransportDerivative D.T (D.S N) (midPhysicalZ D.α D.T (D.F N) D.flow.Φ D.χ sc) s X -
      midPhysicalW D.α D.T (D.F N) D.flow.Φ D.χ sc s X =
      (N:ℝ)⁻¹*midTripleSum (midShiftedResidualDensity D.α D.g s p A F U R X) := by
  intro p A F U R
  obtain ⟨hr,hh,_,hc,hcB,hν,hL,hL₁⟩ := hsc
  have hs' := profileTimeInterval_subset hs
  let p' (t : ℝ) := shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ (micClamp D.T t)
  let A' := midAClamped D.α D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) (D.F N) D.flow.Φ
  have hΦ := cut_path_flow_all D
  have hβ := cut_sub_mix_shell_param D hm ha hN hr
  have hp := cut_sub_mix_primitive_smooth D hΦ (h := sc.h N) hβ
  have hp' : ContDiffOn ℝ 1 (fun q : ℝ × Phase × Phase => p' q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ univ) :=
    hp.contDiffOn.congr (fun q hq => by unfold p'; rw [micClamp_of_mem hq.1])
  have hA := cut_sub_mix_A_smooth D hΦ hm hN hc hcB hν (sc.L N)
  have hβc : ContinuousOn (fun q : ℝ × Phase × Phase =>
      shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N) q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ univ) := by
    apply hβ.cont.continuousOn.congr
    intro q hq
    change _ = shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N) (micClamp D.T q.1) q.2.1 q.2.2
    rw [micClamp_of_mem hq.1]
  have hpF (i j : Phase) : HasDerivWithinAt (fun t => p' t (D.flow.Φ t s i) (D.flow.Φ t s j))
      (F i j) (Icc 0 D.T) s :=
    (cut_sub_mix_primitive_drift D N (sc.r N) hh hs' i j hβc).mono profileTimeInterval_subset
  have hAF (i k : Phase) : HasDerivWithinAt (fun t => A' t (D.flow.Φ t s i) (D.flow.Φ t s k))
      (U i k - R i k) (Icc 0 D.T) s :=
    cut_sub_mix_actual_A_drift D hm hN hc hcB hν hL hL₁ hs i k
  have H := cut_sub_shifted_transport D hs X hX p' A' F U R hp' hA hpF hAF
  have he : p' s = p := by unfold p' p; rw [micClamp_of_mem hs']
  rw [he] at H
  exact (sub_neg_eq_add _ _).trans H

end RieszChaos.ProofsB
