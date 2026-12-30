module

public import RieszChaos.ProofsB.EcVDisc
public import RieszChaos.ProofsB.EcTIdentity
public import RieszChaos.ProofsB.EcURes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- **Discarded inner-sup measurability for the modified setup** (input `hDiscMeas'` of
`ect_identity_conditional`): for each fixed initial time `s ∈ [0,T]`, the terminal supremum of
the discarded backward error of `EcS.ecsModSetup D` is measurable in the configuration. -/
theorem ecv_hDiscMeas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun y : Config N =>
        exactCoulombBackwardErrorDiscInnerSup (EcS.ecsModSetup D) T N s y) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro s hsT
  have hT0 : 0 < T0 := D.base.hT0
  unfold exactCoulombBackwardErrorDiscInnerSup
  exact ecq_sSup_window_measurable (X := Config N) s T
    (fun Z t => exactCoulombBackwardErrorDisc (EcS.ecsModSetup D) T N s t Z)
    (fun Z => ecv_discErr_cont D hT0 hN hTpos hT hsT Z)
    (fun t ht => ecv_discErr_meas D hN hTpos hT hsT
      ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩)

/-- **Conditional identity (the reduction of `ecv_identity`).** The modified-setup inputs
`hDiscMeas'` (proved here as `ecv_hDiscMeas`) and `hRes'` (transferred from `hRes` by
`ecu_hRes_transfer`) are discharged; the path-integrability inputs `hQint'`, `hInts'` and the
joint measurability `hJointMeas'` remain explicit hypotheses (see the notes). -/
theorem ecv_identity_of_path_inputs {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hInc : ExactCoulombTruncatedIncrementBound D T)
    (hRes : ExactCoulombDiscNonPairingBound D T)
    (hQuadTruncSup : ExactCoulombTruncatedQuadraticSupBound D T)
    (hQuadDiscSup : ExactCoulombDiscardedQuadraticSupBound D T)
    (hQint' : ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ExactCoulombQuadraticPathIntegrable (EcS.ecsModSetup D) t N)
    (hInts' : ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable (EcS.ecsModSetup D) T N)
    (hJointMeas' : ∀ᶠ N : ℕ in atTop, Measurable (fun p : Config N × ℝ =>
      (if exactCoulombLambda ((EcS.ecsModSetup D).S N) f p.2 p.1 ≤
          ecGammaStar σ * Real.log (N : ℝ)
        then ecGlobalEnvelope (EcS.ecsModSetup D) T N p.2
          ((EcS.ecsModSetup D).S N p.2 p.1) else 0))) :
    ∃ γ : ℝ, 0 < γ ∧ ExactCoulombStoppedRemainderSmall D T γ :=
  ect_identity_conditional D hTpos hT hInc (ecu_hRes_transfer D hT hRes) hQuadTruncSup
    hQuadDiscSup hQint' hInts' hJointMeas' (ecv_hDiscMeas D hTpos hT)

end RieszChaos.ProofsB
