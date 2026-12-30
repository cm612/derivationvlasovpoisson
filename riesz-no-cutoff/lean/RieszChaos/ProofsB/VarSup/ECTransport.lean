module

public import RieszChaos.ProofsB.EcVTransport
public import RieszChaos.ProofsB.VarSup.ECFree
public import RieszChaos.ProofsB.VarSup.ECForce

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- The transport derivative for the collision-modified flow is jointly measurable
in clamped start time and configuration at each fixed terminal time. -/
theorem varSup_ec_transport {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    Measurable (fun p : ℝ × Config N =>
      softTransportDerivative T ((EcS.ecsModSetup D).S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z)
        (ecwCl t p.1) p.2) := by
  classical
  have hterminal : t ∈ softTimeInterval T0 := ⟨ht.1.le, ht.2.trans hT⟩
  have hsub : softTimeInterval T ⊆ softTimeInterval T0 := Icc_subset_Icc_right hT
  let c (p : ℝ × Config N) := ecwCl t p.1
  have hc : Continuous c := (ecwCl_cont t).comp continuous_fst
  have hmem (p : ℝ × Config N) : c p ∈ softTimeInterval T :=
    ecwCl_mem ht.1.le ht.2 p.1
  let pair (i j : Fin N) (p : ℝ × Config N) := (p.2 i, p.2 j)
  have hpair (i j : Fin N) : Continuous (pair i j) :=
    ((continuous_apply i).comp continuous_snd).prodMk ((continuous_apply j).comp continuous_snd)
  let A (i j : Fin N) (p : ℝ × Config N) :=
    derivWithin (fun r => exactCoulombPhysicalKernel D N t r (p.2 i) (p.2 j))
      (softTimeInterval T) (c p)
  have hA (i j : Fin N) : Measurable (A i j) := by
    apply Continuous.measurable
    have hF := (ect_Aform_contOn D D.base.hT0 hN hterminal).comp_continuous
      (hc.prodMk (hpair i j)) (fun p => ⟨hsub (hmem p), mem_univ _⟩)
    convert hF using 1
    funext p
    exact ((ect_Aform_hasDerivWithinAt D D.base.hT0 hN hterminal (hsub (hmem p))
      (p.2 i) (p.2 j)).mono hsub).derivWithin (uniqueDiffOn_Icc hTpos _ (hmem p))
  let V (i j : Fin N) (p : ℝ × Config N) :=
    (rieszParticleField 2 p.2 i, rieszParticleField 2 p.2 j)
  have hV (i j : Fin N) : Measurable (V i j) :=
    ((ecv_measurable_rieszPF 2 i).comp measurable_snd).prodMk
      ((ecv_measurable_rieszPF 2 j).comp measurable_snd)
  let B (i j : Fin N) (p : ℝ × Config N) :=
    fderiv ℝ (fun z : Phase × Phase => exactCoulombPhysicalKernel D N t (c p) z.1 z.2)
      (pair i j p) (V i j p)
  have hB (i j : Fin N) : Measurable (B i j) := by
    have : OpensMeasurableSpace Phase := Prod.opensMeasurableSpace
    have : OpensMeasurableSpace (Phase × Phase) := Prod.opensMeasurableSpace
    have : OpensMeasurableSpace ((Phase × Phase) × (Phase × Phase)) := Prod.opensMeasurableSpace
    exact (varSup_ec_space_deriv D hN ht.1.le (ht.2.trans hT)).measurable.comp
      (measurable_fst.prodMk ((hpair i j).measurable.prodMk (hV i j)))
  let free (p : ℝ × Config N) :=
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then A i j p + B i j p else 0
  let frozen (p : ℝ × Config N) :=
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then A i j p else 0
  have hfree : Measurable free := by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    by_cases hij : i < j
    · simp only [ite_eq_left hij]
      change Measurable (A i j + B i j)
      exact (hA i j).add (hB i j)
    · simp [hij]
  have hfrozen : Measurable frozen := by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ?_)
    by_cases hij : i < j
    · simpa only [ite_eq_left hij] using hA i j
    · simp [hij]
  have hpiece : Measurable (fun p : ℝ × Config N =>
      if IsCollisionFree p.2 then free p else frozen p) :=
    hfree.ite (measurable_snd (EcS.ecs_measurableSet_free N)) hfrozen
  convert hpiece using 1
  funext p
  by_cases hp : IsCollisionFree p.2
  · simp only [ite_eq_left hp]
    exact ecu_softTD_free (EcS.ecsModSetup D) D.base.hT0 hN hTpos hT hterminal (hmem p) hp
  · simp only [ite_eq_right hp]
    exact ecv_softTD_nonfree D D.base.hT0 hN hTpos hT hterminal (hmem p) hp

end RieszChaos.ProofsB
