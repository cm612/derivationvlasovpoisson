module

public import RieszChaos.ProofsB.ECTruncMeas
public import RieszChaos.ProofsB.EcQSup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## Task (4) support: plain (not almost everywhere) measurability of the truncated error

`exactCoulombTruncatedMeasurable_soft` proves `Measurable` and then weakens it to
`AEMeasurable`; this copy keeps the strong conclusion, which the measurability of
terminal suprema (`ecq_sSup_window_measurable`) needs. -/

set_option maxHeartbeats 600000 in
/-- Measurability in `Z` of the truncated exact-Coulomb backward error for
terminal times in the soft interval.  (The only obstruction to the unrestricted
`ExactCoulombTruncatedMeasurable` is that `Pkernel` is unconstrained by the
record outside the soft time interval.) -/
theorem ecq_truncatedMeasurable_strong
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ t ∈ softTimeInterval T0,
        Measurable (fun Z : Config N =>
          exactCoulombBackwardErrorTruncated D T N s t Z) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro s hsT t ht
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hsT.1, hsT.2.trans hT⟩
  have hPcd := contDiff_physKernel_phase (N := N) D hsT0 ht
  -- measurability of the directional derivative components
  have hposFirst : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      pairKernelPositionDerivFirst
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
        (configVelocity Z i)) := by
    intro i j
    have hv : Measurable (fun Z : Config N =>
        ((phasePositionTangent (configVelocity Z i) : Phase), (0 : Phase))) := by
      refine Measurable.prodMk ?_ measurable_const
      unfold phasePositionTangent
      exact (measurable_configVelocity_coord i).prodMk measurable_const
    have h := measurable_fderiv_apply_pair hPcd hv i j
    simpa [pairKernelPositionDerivFirst, Function.comp_def] using h
  have hposSecond : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      pairKernelPositionDerivSecond
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
        (configVelocity Z j)) := by
    intro i j
    have hv : Measurable (fun Z : Config N =>
        ((0 : Phase), (phasePositionTangent (configVelocity Z j) : Phase))) := by
      refine Measurable.prodMk measurable_const ?_
      unfold phasePositionTangent
      exact (measurable_configVelocity_coord j).prodMk measurable_const
    have h := measurable_fderiv_apply_pair hPcd hv i j
    simpa [pairKernelPositionDerivSecond, Function.comp_def] using h
  have hvelFirst : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      pairKernelVelocityDerivFirst
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
        (regularisedAcceleration χ (exactTruncationScale N) Z i)) := by
    intro i j
    have hv : Measurable (fun Z : Config N =>
        ((phaseVelocityTangent
            (regularisedAcceleration χ (exactTruncationScale N) Z i) : Phase),
          (0 : Phase))) := by
      refine Measurable.prodMk ?_ measurable_const
      unfold phaseVelocityTangent
      exact measurable_const.prodMk (measurable_regularisedAcceleration_coord D hN i)
    have h := measurable_fderiv_apply_pair hPcd hv i j
    simpa [pairKernelVelocityDerivFirst, Function.comp_def] using h
  have hvelSecond : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      pairKernelVelocityDerivSecond
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
        (regularisedAcceleration χ (exactTruncationScale N) Z j)) := by
    intro i j
    have hv : Measurable (fun Z : Config N =>
        ((0 : Phase), (phaseVelocityTangent
            (regularisedAcceleration χ (exactTruncationScale N) Z j) : Phase))) := by
      refine Measurable.prodMk measurable_const ?_
      unfold phaseVelocityTangent
      exact measurable_const.prodMk (measurable_regularisedAcceleration_coord D hN j)
    have h := measurable_fderiv_apply_pair hPcd hv i j
    simpa [pairKernelVelocityDerivSecond, Function.comp_def] using h
  -- derivative in the initial time
  have hderiv : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
        (softTimeInterval T) s) := fun i j =>
    measurable_derivWithin_physKernel D hN hTpos hT hsT ht i j
  -- free transport term
  have hfree : Measurable (fun Z : Config N =>
      exactCoulombFreeTransportTerm D T N s t Z) := by
    unfold exactCoulombFreeTransportTerm
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs with hij
    · exact ((hderiv i j).add (hposFirst i j)).add (hposSecond i j)
    · exact measurable_const
  -- truncated force term
  have hforce : Measurable (fun Z : Config N =>
      exactCoulombTruncatedForceTerm D N s t Z) := by
    unfold exactCoulombTruncatedForceTerm
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs with hij
    · exact (hvelFirst i j).add (hvelSecond i j)
    · exact measurable_const
  -- regularised pair kernel
  have hbmeas : Measurable (Function.uncurry (bKernel
      (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s)) := by
    have hK : Measurable (fun p : Phase × Phase =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2) :=
      measurable_regularisedLinearisedKernel_soft hχ hf hsT0 hd.le
    have hswap : Measurable (fun p : Phase × Phase =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.2 p.1) := by
      have h := hK.comp measurable_swap
      have hfun : (fun p : Phase × Phase =>
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2) ∘ Prod.swap =
          fun p : Phase × Phase =>
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.2 p.1 := rfl
      rwa [hfun] at h
    have hfun : Function.uncurry (bKernel (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s) =
        fun p : Phase × Phase =>
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2 +
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.2 p.1 := by
      funext p
      simp [bKernel, symmetrisedKernel, transposedKernel, Function.uncurry]
    rw [hfun]
    exact hK.add hswap
  have hbavg : Measurable (fun Z : Config N =>
      pairKernelAverage (bKernel (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s) Z) :=
    measurable_pairKernelAverage hbmeas
  -- quadratic term
  have hquad : Measurable (Function.uncurry
      (exactCoulombBackwardTruncatedQuadraticKernel D N s t)) :=
    measurable_exactCoulombBackwardTruncatedQuadraticKernel D hN hsT0 ht
  have hquadavg : Measurable (fun Z : Config N =>
      pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) :=
    measurable_pairKernelAverage hquad
  -- assemble
  have hM : Measurable (fun Z : Config N =>
      exactCoulombBackwardErrorTruncated D T N s t Z) := by
    unfold exactCoulombBackwardErrorTruncated exactCoulombTruncatedTransportOperator
    exact ((((hfree.add hforce).add hbavg).add measurable_const).add hquadavg)
  exact hM

end RieszChaos.ProofsB
