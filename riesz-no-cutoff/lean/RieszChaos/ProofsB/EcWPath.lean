module

public import RieszChaos.ProofsB.EcWReg
public import RieszChaos.ProofsB.EcTPath
public import RieszChaos.ProofsB.EcSTransfer

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

set_option maxHeartbeats 800000 in
/-- The truncated backward quadratic kernel is jointly continuous in `(s, z, z')` on
`[0,T] × Phase × Phase` for each fixed terminal time `t ∈ [0,T]`. -/
theorem ecw_truncQuad_joint {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ContinuousOn (fun p : ℝ × Phase × Phase =>
        exactCoulombBackwardTruncatedQuadraticKernel D N p.1 t p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ (univ ×ˢ univ)) := by
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) T, s ∈ softTimeInterval T0 :=
    fun s hs => ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := hsub t ht
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have hΦc : ContinuousOn (fun q : ℝ × Phase => D.Φ 0 q.1 q.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    hΦ.contDiffOn_backward.continuousOn
  have hm1 : Continuous (fun p : ℝ × Phase × Phase => ((p.1, p.2.1) : ℝ × Phase)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hm2 : Continuous (fun p : ℝ × Phase × Phase => ((p.1, p.2.2) : ℝ × Phase)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hz1 : ContinuousOn (fun p : ℝ × Phase × Phase => D.Φ 0 p.1 p.2.1)
      (Set.Icc (0 : ℝ) T ×ˢ (univ ×ˢ univ)) :=
    hΦc.comp (s := Set.Icc (0 : ℝ) T ×ˢ (univ ×ˢ univ)) hm1.continuousOn
      (fun p hp => ⟨hsub p.1 hp.1, mem_univ _⟩)
  have hz2 : ContinuousOn (fun p : ℝ × Phase × Phase => D.Φ 0 p.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ (univ ×ˢ univ)) :=
    hΦc.comp (s := Set.Icc (0 : ℝ) T ×ˢ (univ ×ˢ univ)) hm2.continuousOn
      (fun p hp => ⟨hsub p.1 hp.1, mem_univ _⟩)
  have hg : ContinuousOn (fun p : ℝ × Phase × Phase =>
      ((p.1, (D.Φ 0 p.1 p.2.1, D.Φ 0 p.1 p.2.2)) : ℝ × Phase × Phase))
      (Set.Icc (0 : ℝ) T ×ˢ (univ ×ˢ univ)) :=
    continuous_fst.continuousOn.prodMk (hz1.prodMk hz2)
  have hmaps : Set.MapsTo (fun p : ℝ × Phase × Phase =>
      ((p.1, (D.Φ 0 p.1 p.2.1, D.Φ 0 p.1 p.2.2)) : ℝ × Phase × Phase))
      (Set.Icc (0 : ℝ) T ×ˢ (univ ×ˢ univ)) (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) :=
    fun p hp => ⟨hsub p.1 hp.1, mem_univ _, mem_univ _⟩
  have hcomp := (ecw_proj_joint D hN htT0).comp (s := Set.Icc (0 : ℝ) T ×ˢ (univ ×ˢ univ)) hg hmaps
  refine hcomp.congr (fun p hp => ?_)
  exact exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D hT hN hp.1 ht p.2.1 p.2.2

set_option maxHeartbeats 800000 in
/-- Along a collision-free path the truncated quadratic pair average is continuous in the
initial time on `[0,T]`. -/
theorem ecw_truncQuad_pathCont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow 2 S) {Z0 : Config N}
    (hZ0 : IsCollisionFree Z0) :
    ContinuousOn (fun s : ℝ =>
        pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) (S s Z0))
      (Set.Icc (0 : ℝ) T) := by
  have hpath : Continuous (fun u : ℝ => S u Z0) := ect_traj_continuous hS hZ0
  have hK := ecw_truncQuad_joint D hT hN ht
  have hterm : ∀ i j : Fin N, ContinuousOn (fun s : ℝ =>
      if i < j then exactCoulombBackwardTruncatedQuadraticKernel D N s t (S s Z0 i) (S s Z0 j)
      else 0) (Set.Icc (0 : ℝ) T) := by
    intro i j
    by_cases hij : i < j
    · simp only [if_pos hij]
      have hJ : Continuous (fun s : ℝ =>
          ((s, (S s Z0 i, S s Z0 j)) : ℝ × Phase × Phase)) :=
        continuous_id.prodMk
          (((continuous_apply i).comp hpath).prodMk ((continuous_apply j).comp hpath))
      exact hK.comp (s := Set.Icc (0 : ℝ) T) hJ.continuousOn
        (fun s hs => ⟨hs, mem_univ _, mem_univ _⟩)
    · simp only [if_neg hij]
      exact continuousOn_const
  unfold pairKernelAverage
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => hterm i j)

set_option maxHeartbeats 800000 in
/-- Interval integrability on `[0,t]` of the truncated quadratic pair average along a
collision-free path, for each terminal time `t ∈ (0,T]`. -/
theorem ecw_truncQuad_intervalInt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow 2 S) {Z0 : Config N}
    (hZ0 : IsCollisionFree Z0) :
    IntervalIntegrable (fun s : ℝ =>
        pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) (S s Z0))
      volume 0 t := by
  have hc := ecw_truncQuad_pathCont D hT hN ⟨ht.1.le, ht.2⟩ S hS hZ0
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le ht.1.le]
  exact hc.mono (Set.Icc_subset_Icc le_rfl ht.2)

/-- The truncated component of `EcFixedPathIntegrable` for the modified setup
`EcS.ecsModSetup D₀`: the truncated quadratic pair average is interval integrable on `[0,t]`
along every collision-free initial configuration. -/
theorem ecw_truncQuad_fixed {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D₀ : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T)
    {Z0 : Config N} (hZ0 : IsCollisionFree Z0) :
    IntervalIntegrable (fun s : ℝ =>
        pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel (EcS.ecsModSetup D₀) N s t)
          ((EcS.ecsModSetup D₀).S N s Z0)) volume 0 t :=
  ecw_truncQuad_intervalInt (EcS.ecsModSetup D₀) hT hN ht ((EcS.ecsModSetup D₀).S N)
    ((EcS.ecsModSetup D₀).flow N) hZ0

end RieszChaos.ProofsB
