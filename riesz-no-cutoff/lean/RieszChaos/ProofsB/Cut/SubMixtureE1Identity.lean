module

public import RieszChaos.ProofsB.Cut.SubMixturePair
public import RieszChaos.ProofsB.Cut.SubMixturePrimitive
public import RieszChaos.ProofsB.Cut.OuterMixBalance
public import RieszChaos.ProofsB.Cut.CoulMixtureMidpoint
public import RieszChaos.ProofsB.Mid.MidPhysicalData

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.N2

noncomputable def cut_sub_mix_e1_raw (D : CutTrial) (sc : MidScales) {N : ℕ} (s : ℝ)
    (X : Config N) : ℝ :=
  particleTransportDerivative D.T (D.S N)
    (midPhysicalP D.α D.T (D.F N) D.flow.Φ D.χ sc) s X +
  pairKernelAverage (shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N) s) X +
  midPhysicalW D.α D.T (D.F N) D.flow.Φ D.χ sc s X

set_option maxHeartbeats 730000 in
theorem cut_sub_mix_e1_raw_ae (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 1 ≤ N) (sc : MidScales) {s : ℝ} (hs : s ∈ Icc 0 D.T)
    (hr : 0 < sc.r N) (hh : 0 < sc.h N) :
    let p := shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ s
    let G := midPrimitiveG p
    let R := centredKernel D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s
    let V := pairKernelAverage (N := N) (fun i j => (sc.h N)⁻¹ *
      shlHint D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ s i j)
    cut_sub_mix_e1_raw D sc s =ᵐ[productLaw (D.F N) s N]
      (fun X => V X + (cut_outer_force_sum D.α G (rieszField D.α D.g s) X - midForceTriple G R X)) := by
  intro p G R V
  let β := shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N)
  let pp := shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ
  have hβ := cut_sub_mix_shell_param D hm ha hN hr
  have hp := cut_sub_mix_primitive_smooth D (cut_path_flow_all D) (h := sc.h N) hβ
  have hP : CutParam (fun t (q : Phase × Phase) => pp t q.1 q.2) := cut_param_smooth hp
  have hβc : ContinuousOn (fun q : ℝ × Phase × Phase => β q.1 q.2.1 q.2.2)
      (profileTimeInterval D.T ×ˢ univ) := by
    apply hβ.cont.continuousOn.congr
    intro q hq
    change β q.1 q.2.1 q.2.2 = β (micClamp D.T q.1) q.2.1 q.2.2
    rw [micClamp_of_mem hq.1]
  have hPg : ContinuousOn (fun q : ℝ × Phase × Phase =>
      fderiv ℝ (fun w : Phase × Phase => pp q.1 w.1 w.2) q.2)
      (profileTimeInterval D.T ×ˢ univ) := hP.der.continuousOn
  have hPd (t : ℝ) (_ : t ∈ profileTimeInterval D.T) (w : Phase × Phase) :
      DifferentiableAt ℝ (fun q : Phase × Phase => pp t q.1 q.2) w := hP.diff t w
  have hf := cut_coul_ae_collisionFree (D.meas N hN s (profileTimeInterval_subset hs)) N
  filter_upwards [hf] with X hX
  have H := cut_sub_pair_retained_transport D (N := N) hh hβc hPd hPg hs hX R
  have hI := cut_outer_mix_balance D.α G (rieszField D.α D.g s) (rieszField D.α D.g s) R X
  have hz : cut_outer_defect_sum G (rieszField D.α D.g s) (rieszField D.α D.g s) X = 0 := by
    unfold cut_outer_defect_sum midPairSum
    simp
  dsimp only at hI
  rw [hz,add_zero] at hI
  change cut_sub_mix_e1_raw D sc s X = _
  unfold cut_sub_mix_e1_raw midPhysicalP midPhysicalW
  rw [← sub_eq_add_neg]
  rw [hI]
  simpa only [V,G,p,R,midPrimitiveG,midOrderedPair,midPairSum,midForceTriple,add_assoc] using H

end RieszChaos.ProofsB
