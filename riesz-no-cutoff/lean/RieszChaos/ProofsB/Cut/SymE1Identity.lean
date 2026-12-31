module
public import RieszChaos.ProofsB.Cut.SymRegPrimitive
public import RieszChaos.ProofsB.Cut.SubMixtureE1Identity
public import RieszChaos.ProofsB.Cut.SymE1Pair
@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.N2

set_option maxHeartbeats 700000 in
theorem cut_sym_e1_raw_ae (D : CutTrial) (R₀ : ℕ → ℝ) (h : cut_sym_data D R₀)
    {N : ℕ} (sc : MidScales) {s : ℝ} (hs : s ∈ Icc 0 D.T)
    (hr : 0 < sc.r N) (hh : 0 < sc.h N) :
    let p := cut_sym_p D R₀ N (sc.r N) (sc.h N) s
    let G := midPrimitiveG p
    let K := centredKernel 2 D.g D.χ (sc.B N) (sc.c N) (sc.nu N) D.flow.Φ s s
    let V := pairKernelAverage (N := N)
      (fun i j => (sc.h N)⁻¹ * cut_sym_hint D R₀ N (sc.r N) (sc.h N) s i j)
    cut_sym_e1_raw D R₀ sc s =ᵐ[productLaw D.g s N]
      (fun X => V X + (cut_outer_force_sum 2 G (rieszField 2 D.g s) X - midForceTriple G K X)) := by
  intro p G K V
  let β := cut_sym_Q D R₀ N (sc.r N)
  let pp := cut_sym_p D R₀ N (sc.r N) (sc.h N)
  have hp := cut_sym_p_smooth D R₀ h N hr (sc.h N)
  have hP : CutParam (fun t (q : Phase×Phase) => pp t q.1 q.2) := cut_param_smooth hp
  have hβc := cut_sym_Q_continuousOn D R₀ h N hr
  have hPg : ContinuousOn (fun q : ℝ×Phase×Phase =>
      fderiv ℝ (fun w : Phase×Phase => pp q.1 w.1 w.2) q.2)
      (profileTimeInterval D.T ×ˢ univ) := hP.der.continuousOn
  have hPd (t : ℝ) (_ : t ∈ profileTimeInterval D.T) (w : Phase×Phase) :
      DifferentiableAt ℝ (fun q : Phase×Phase => pp t q.1 q.2) w := hP.diff t w
  have hf := cut_coul_ae_collisionFree ((h.base.schwartz.contDiff s
    (profileTimeInterval_subset hs)).continuous.measurable) N
  filter_upwards [hf] with X hX
  have H := cut_sym_pair_retained_transport D R₀ h (N := N) (r := sc.r N) hh hβc hPd hPg hs hX K
  have hI := cut_outer_mix_balance 2 G (rieszField 2 D.g s) (rieszField 2 D.g s) K X
  have hz : cut_outer_defect_sum G (rieszField 2 D.g s) (rieszField 2 D.g s) X = 0 := by
    unfold cut_outer_defect_sum midPairSum
    simp
  dsimp only at hI
  rw [hz,add_zero] at hI
  unfold cut_sym_e1_raw cut_sym_raw_P cut_sym_raw_W
  rw [← sub_eq_add_neg,hI]
  simpa only [V,G,p,K,midPrimitiveG,midOrderedPair,midPairSum,midForceTriple,add_assoc] using H

end RieszChaos.ProofsB
