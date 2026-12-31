module

public import RieszChaos.ProofsB.Cut.SubMixtureActualDrift
public import RieszChaos.ProofsB.Cut.CoulMixtureMidpoint

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.N2

noncomputable def cut_sub_mix_raw_residual (D : CutTrial) (sc : MidScales)
    {N : ℕ} (s : ℝ) (X : Config N) : ℝ :=
  let p := shlP D.T (sc.h N) D.α D.χ (sc.r N) (D.F N) D.flow.Φ s
  let A := midAClamped D.α D.T D.χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) (D.F N) D.flow.Φ s
  let F := micTriDrift D.T (sc.h N) (shellSymmetrisedKernel D.α D.χ (sc.r N) (D.F N)) D.flow.Φ s
  let U (i k : Phase) := (sc.L N)⁻¹ • n2LU D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s D.flow.Φ i k
  let R := centredKernel D.α (D.F N) D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s
  (N:ℝ)⁻¹*midTripleSum (midShiftedResidualDensity D.α D.g s p A F U R X)

set_option maxHeartbeats 670000 in
theorem cut_sub_mix_actual_residual_ae (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 1 ≤ N) (sc : MidScales) (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    (fun X => particleTransportDerivative D.T (D.S N)
      (midPhysicalZ D.α D.T (D.F N) D.flow.Φ D.χ sc) s X -
      midPhysicalW D.α D.T (D.F N) D.flow.Φ D.χ sc s X)
      =ᵐ[productLaw (D.F N) s N] cut_sub_mix_raw_residual D sc s := by
  have hfree := cut_coul_ae_collisionFree (D.meas N hN s (profileTimeInterval_subset hs)) N
  exact hfree.mono fun X hX => cut_sub_mix_actual_shifted_transport D hm ha hN sc hsc hs X hX

end RieszChaos.ProofsB
