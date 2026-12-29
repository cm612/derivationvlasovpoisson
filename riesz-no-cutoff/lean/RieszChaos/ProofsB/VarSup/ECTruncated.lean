module

public import RieszChaos.ProofsB.VarSup.ECFree
public import RieszChaos.ProofsB.VarSup.ECForce
public import RieszChaos.ProofsB.VarSup.ECPairing
public import RieszChaos.ProofsB.VarSup.ECQuad

@[expose] public section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace RieszChaos.ProofsB

/-- The truncated backward error is continuous in initial time and
configuration at each positive terminal time after clamping. -/
theorem varSup_ec_truncated {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    Continuous (fun p : ℝ × Config N =>
      exactCoulombBackwardErrorTruncated D T N (ecwCl t p.1) t p.2) := by
  let R := softCutoffScale σ N
  let K := regularisedLinearisedKernel 2 χ R f
  have hR : 0 < R := softCutoffScale_pos (show 0 < N from hN)
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  let c (p : ℝ × Phase × Phase) := ecwCl t p.1
  have hc : Continuous c := (ecwCl_cont t).comp continuous_fst
  have hmem (p : ℝ × Phase × Phase) : c p ∈ softTimeInterval T0 :=
    ecwCl_mem ht.1.le (ht.2.trans hT) p.1
  have hscore := (soft_velocityScore_continuousOn D.base.limiting D.base.hT0).comp_continuous
    (hc.prodMk (continuous_snd.fst : Continuous (fun p : ℝ × Phase × Phase => p.2.1)))
    (fun p => ⟨hmem p, mem_univ _⟩)
  have hfieldOn := ecm1_regField_continuousOn D.base.limiting D.base.hT0 D.base.cutoff hR
  have hfield := hfieldOn.comp_continuous (hc.prodMk
      (continuous_snd.fst.fst : Continuous (fun p : ℝ × Phase × Phase => p.2.1.1)))
      (fun p => ⟨hmem p, mem_univ _⟩)
  have hforce : Continuous (fun p : ℝ × Phase × Phase =>
      regularisedKernel 2 χ R (p.2.1.1 - p.2.2.1)) :=
    (Proofs.pr_regKernel_continuous hα D.base.cutoff hR).comp
      (continuous_snd.fst.fst.sub continuous_snd.snd.fst)
  have hreg : Continuous (fun p : ℝ × Phase × Phase => K (c p) p.2.1 p.2.2) :=
    hscore.inner (hforce.sub hfield)
  have hB : Continuous (fun p : ℝ × Config N =>
      pairKernelAverage (bKernel K (ecwCl t p.1)) p.2) := by
    have hterm (i j : Fin N) : Continuous (fun p : ℝ × Config N =>
        K (ecwCl t p.1) (p.2 i) (p.2 j)) := by
      let q (p : ℝ × Config N) : ℝ × Phase × Phase := (p.1, p.2 i, p.2 j)
      have hq : Continuous q := continuous_fst.prodMk
        (((continuous_apply i).comp continuous_snd).prodMk
          ((continuous_apply j).comp continuous_snd))
      have hprod := hreg.comp hq
      dsimp only [Function.comp_def] at hprod
      exact hprod
    unfold pairKernelAverage bKernel symmetrisedKernel transposedKernel
    refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_)
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact (hterm i j).add (hterm j i)
    · simp only [hij, ite_false]
      exact continuous_const
  unfold exactCoulombBackwardErrorTruncated exactCoulombTruncatedTransportOperator
  exact (((varSup_ec_free D hTpos hT hN ht).add (varSup_ec_force D hTpos hT hN ht)).add hB).add
    ((varSup_ec_pair_trunc D hTpos hT hN ht).comp continuous_fst) |>.add
      (varSup_ec_quad_trunc D hTpos hT hN ht)

/-- Along a collision-free particle trajectory the truncated error is
interval-integrable up to each positive terminal time. -/
theorem varSup_ec_truncated_int {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) {Z0 : Config N} (hZ0 : IsCollisionFree Z0) :
    IntervalIntegrable (fun s : ℝ => exactCoulombBackwardErrorTruncated D T N s t (D.S N s Z0))
      volume 0 t := by
  have hclamp := (varSup_ec_truncated D hTpos hT hN ht).comp
    (continuous_id.prodMk (ect_traj_continuous (D.flow N) hZ0))
  have hc : ContinuousOn
      (fun s : ℝ => exactCoulombBackwardErrorTruncated D T N s t (D.S N s Z0)) (Icc 0 t) :=
    hclamp.continuousOn.congr fun s hs => by
      change exactCoulombBackwardErrorTruncated D T N s t (D.S N s Z0) =
        exactCoulombBackwardErrorTruncated D T N (ecwCl t s) t (D.S N s Z0)
      rw [ecwCl_eq hs]
  exact hc.intervalIntegrable_of_Icc ht.1.le

end RieszChaos.ProofsB
