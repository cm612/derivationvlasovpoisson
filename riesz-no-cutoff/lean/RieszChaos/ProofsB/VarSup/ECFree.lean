module

public import RieszChaos.ProofsB.EcWDiscMeas
public import RieszChaos.ProofsB.EcTAB

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- The free-transport term is jointly continuous in clamped time and
configuration for every fixed terminal time in the observation window. -/
theorem varSup_ec_free {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    Continuous (fun p : ℝ × Config N => exactCoulombFreeTransportTerm D T N
      (ecwCl t p.1) t p.2) := by
  let _ : ContinuousSMul ℝ Pos := inferInstance
  let _ : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  have hterminal : t ∈ softTimeInterval T0 := ⟨ht.1.le, ht.2.trans hT⟩
  have hsub : softTimeInterval T ⊆ softTimeInterval T0 := Icc_subset_Icc_right hT
  let c (p : ℝ × Config N) := ecwCl t p.1
  have hc : Continuous c := (ecwCl_cont t).comp continuous_fst
  have hmem (p : ℝ × Config N) : c p ∈ softTimeInterval T :=
    ecwCl_mem ht.1.le ht.2 p.1
  let pair (i j : Fin N) (p : ℝ × Config N) := (p.2 i, p.2 j)
  have hpair (i j : Fin N) : Continuous (pair i j) :=
    ((continuous_apply i).comp continuous_snd).prodMk
      ((continuous_apply j).comp continuous_snd)
  have htime (i j : Fin N) : Continuous (fun p : ℝ × Config N =>
      derivWithin (fun s => exactCoulombPhysicalKernel D N t s (p.2 i) (p.2 j))
        (softTimeInterval T) (c p)) := by
    have hA := (ect_Aform_contOn D D.base.hT0 hN hterminal).comp_continuous
      (hc.prodMk (hpair i j)) (fun p => ⟨hsub (hmem p), mem_univ _⟩)
    convert hA using 1
    funext p
    exact ((ect_Aform_hasDerivWithinAt D D.base.hT0 hN hterminal (hsub (hmem p))
      (p.2 i) (p.2 j)).mono hsub).derivWithin (uniqueDiffOn_Icc hTpos _ (hmem p))
  have hspace (i j : Fin N) (v : ℝ × Config N → Phase × Phase) (hv : Continuous v) :
      Continuous (fun p => fderiv ℝ (fun e : Phase × Phase =>
        exactCoulombPhysicalKernel D N t (c p) e.1 e.2) (pair i j p) (v p)) := by
    have hB := (ect_B_cont D D.base.hT0 hN hterminal).comp_continuous
      (hc.prodMk ((hpair i j).prodMk hv))
      (fun p => ⟨hsub (hmem p), mem_univ _, mem_univ _⟩)
    convert hB using 1
    funext p
    simp only [exactCoulombPhysicalKernel, Function.comp_apply]
    rw [(ect_P_hasFDerivAt D hN (hsub (hmem p)) hterminal (pair i j p)).fderiv,
      ContinuousLinearMap.comp_apply,
      ect_space_deriv_eq (F := ect_F3 D) (ect_F3_contDiffOn D) (hsub (hmem p)) (pair i j p) (v p)]
  have hvel (i : Fin N) : Continuous (fun p : ℝ × Config N =>
      phasePositionTangent (configVelocity p.2 i)) :=
    (((continuous_apply i).comp continuous_snd).snd).prodMk continuous_const
  unfold exactCoulombFreeTransportTerm
  dsimp only
  refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [hij, ite_true, pairKernelPositionDerivFirst, pairKernelPositionDerivSecond]
    exact ((htime i j).add (hspace i j _ ((hvel i).prodMk continuous_const))).add
      (hspace i j _ (continuous_const.prodMk (hvel j)))
  · simp only [hij, ite_false]
    exact continuous_const

end RieszChaos.ProofsB
