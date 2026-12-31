module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- The joint derivative within the time cylinder gives the velocity
gradient everywhere on the cylinder, including both time endpoints. -/
theorem mthree_score_joint_continuous {T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 < T)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (profileTimeInterval T ×ˢ (univ : Set Phase)))
    (hpos : ∀ t ∈ profileTimeInterval T, ∀ z, f t z ≠ 0) :
    ContinuousOn (Function.uncurry (velocityScore f))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  let I := profileTimeInterval T ×ˢ (univ : Set Phase)
  let L : ℝ × Phase → ℝ := fun p => Real.log (f p.1 p.2)
  let V : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  have hL : ContDiffOn ℝ 1 L I := hf.log (fun p hp => hpos p.1 hp.1 p.2)
  have hI : UniqueDiffOn ℝ I :=
    (uniqueDiffOn_Icc (show (0 : ℝ) < T + 1 by linarith)).prod uniqueDiffOn_univ
  have hD : ContinuousOn (fun p => (fderivWithin ℝ L I p).comp V) I :=
    (hL.continuousOn_fderivWithin hI (by norm_num)).clm_comp continuousOn_const
  refine ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hD).congr ?_
  intro p hp
  change velocityScore f p.1 p.2 = _
  rw [velocityScore_of_ne_zero _ _ _ (hpos p.1 hp.1 p.2), gradient]
  congr 1
  let J : Pos → ℝ × Phase := fun v => (p.1, (p.2.1, v))
  have hJ : HasFDerivAt J V p.2.2 := by
    simpa [J, V, Function.comp_def] using
      (hasFDerivAt_prodMk_right p.1 p.2).comp p.2.2 (hasFDerivAt_prodMk_right p.2.1 p.2.2)
  have hm : MapsTo J univ I := fun z _ => ⟨hp.1, mem_univ _⟩
  have hLd := ((hL p hp).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hcomp := hLd.comp p.2.2 hJ.hasFDerivWithinAt hm
  exact (hcomp.hasFDerivAt Filter.univ_mem).fderiv

/-- The clamped symbol is jointly continuous in all three trial regimes. -/
theorem cut_symbol_continuous (D : CutTrial) : ∀ N, 1 ≤ N →
    Continuous (Function.uncurry (fun t => D.a N (flowClamp D.T t))) := by
  intro N hN
  let I := profileTimeInterval D.T ×ˢ (univ : Set Phase)
  let C : ℝ × Phase → ℝ × Phase := fun p => (flowClamp D.T p.1, p.2)
  have hC : Continuous C := ((continuous_flowClamp _).comp continuous_fst).prodMk continuous_snd
  suffices ha : ContinuousOn (Function.uncurry (D.a N)) I by
    exact continuousOn_univ.mp (ha.comp hC.continuousOn (fun p _ =>
      ⟨flowClamp_mem D.hT p.1, mem_univ p.2⟩))
  rcases D.regime with ⟨_, hbase, hscore | hpoly⟩ | ⟨hmix, hscore⟩
  · rw [hscore.2 N]
    exact mthree_score_joint_continuous D.hT hbase.classical.contDiffOn
      (fun t ht z => (hbase.positive t ht z).ne')
  · obtain ⟨A, hA, hsame⟩ := hpoly.2.2
    rw [hsame N]
    exact hA.continuous
  · rcases hscore with hscore | ⟨_, hsmall⟩
    swap
    · have hcl : ContinuousOn (Function.uncurry fun t => D.a N (flowClamp D.T t)) I :=
        (hsmall.cont N hN).continuousOn
      refine hcl.congr fun p hp => ?_
      change D.a N p.1 p.2 = D.a N (flowClamp D.T p.1) p.2
      rw [flowClamp_eq_of_mem hp.1]
    obtain ⟨G, hG, hGreg, _, _, _, _, _, hform⟩ := hmix.mixture
    let η := min (1 / 2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hη : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos hN' _)
    have hη₁ : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hback : ContDiffOn ℝ 1 (fun p : ℝ × Phase => D.flow.Φ 0 p.1 p.2) I :=
      D.frame.characteristics.contDiffOn_backward
    have hG1 : ContDiff ℝ 1 G := hGreg.of_le (by simp)
    have hGcomp := hG1.comp_contDiffOn hback
    have hF : ContDiffOn ℝ 1 (Function.uncurry (D.F N)) I :=
      ((contDiffOn_const.mul hmix.classical.contDiffOn).add
        (contDiffOn_const.mul hGcomp)).congr
        (fun p hp => hform N p.1 p.2 hp.1)
    rw [hscore N]
    refine mthree_score_joint_continuous D.hT hF (fun t ht z => ?_)
    rw [hform N t z ht]
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hη₁) (hmix.nonnegative t ht z))
      (mul_pos hη (hG _))).ne'

end RieszChaos.ProofsB
