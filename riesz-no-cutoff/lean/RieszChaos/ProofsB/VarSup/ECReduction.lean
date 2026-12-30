module

public import RieszChaos.ProofsB.VarSup.ECStopped
public import RieszChaos.ProofsB.EcVFinal
public import RieszChaos.ProofsB.EcWQuad

/-! # Reduction of the exact-Coulomb identity to estimates inside the time window -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal

/-- Localized version of the path reduction in EcVFinal.
Only the stopped integrand restricted to the interval is used. -/
theorem varSup_ec_reduction {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hInc : ExactCoulombTruncatedIncrementBound D T)
    (hRes : ExactCoulombDiscNonPairingBound D T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T)
    (hInts : ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable (EcS.ecsModSetup D) T N)
    (hJoint : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      if p.2 ∈ Set.Ioc (0 : ℝ) T then
        (if exactCoulombLambda ((EcS.ecsModSetup D).S N) f p.2 p.1 ≤ ecGammaStar σ * Real.log (N : ℝ)
          then ecGlobalEnvelope (EcS.ecsModSetup D) T N p.2 ((EcS.ecsModSetup D).S N p.2 p.1)
          else 0) else 0)) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ := by
  let E := EcS.ecsModSetup D
  let _ := ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hQint := ecw_hQint D D.base.limiting D.base.cutoff D.base.hT0 hT
  have hTel : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombBackwardTelescopes E t N := by
    filter_upwards [hQint, eventually_ge_atTop 1] with N hQ hN
    intro t ht
    exact exactCoulomb_backwardTelescopes_of_pathFTC_and_split E N hN ht.1 (ht.2.trans hT)
      (ect_pkernel_FTC E D.base.hT0 hN hTpos hT t ht)
      (exactCoulombPairingSplit_proof E hN ht.1 (ht.2.trans hT)) (hQ t ht)
  have hc := EcS.ecs_hCont E hTpos hT
  have hm : ∀ᶠ N : ℕ in atTop, EcGlobalTermMeasurable E T N := by
    filter_upwards [ecq_truncInnerSup_measurable E hTpos hT hc,
      ecv_hDiscMeas D hTpos hT, EcS.ecs_hQuadMeas E hTpos hT] with N ha hb hd
    exact fun s hs => ⟨ha s hs, hb s hs, hd s hs⟩
  have hL2 := ecr_truncatedL2_reduction E hTpos hT (exactCoulombTruncatedSelfZero_proof E hTpos hT)
    hc (ecr_truncatedMeasurable_proof E hTpos hT) hInc
  have hTr : ExactCoulombTruncatedSupL1Bound E T := by
    refine exactCoulomb_truncatedSupL1Bound_of_L2 E hTpos hT hL2 ?_
    filter_upwards [hm] with N hM s hs
    exact (hM s hs).1.aemeasurable
  have hDi := exactCoulomb_discardedSupL1Bound_of_nonPairing E hTpos hT
    (ecu_hRes_transfer D hT hRes)
  have hγ := ecGammaStar_pos D.base.hσ0 D.base.hσ
  exact ⟨ecGammaStar σ,hγ,EcS.ecs_stoppedRemainder_transfer D D.base.limiting D.base.hT0
    (varSup_ec_stopped E hTpos hT hγ (ecGammaStar_lt D.base.hσ0 D.base.hσ)
      hTel hTr hDi hQuadTruncSup hQuadDiscSup hInts hJoint hm D.base.hσ0 D.base.hσ)⟩

end RieszChaos.ProofsB
