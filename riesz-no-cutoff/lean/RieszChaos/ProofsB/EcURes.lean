module

public import RieszChaos.ProofsB.EcSTransfer
public import RieszChaos.ProofsB.M3DiscardedAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The modified flow agrees with the original flow at every time on collision-free
configurations. -/
lemma ecu_S_eq_free {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (Z : Config N) (hZ : IsCollisionFree Z)
    (s : ℝ) :
    (EcS.ecsModSetup D).S N s Z = D.S N s Z := by
  show EcS.ecsModFlow (D.S N) s Z = D.S N s Z
  simp [EcS.ecsModFlow, hZ]

/-- The discarded transport term agrees for the modified flow at collision-free
configurations (the explicit truncated operator does not involve the flow). -/
lemma ecu_transportTerm_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) (s t : ℝ) (Z : Config N)
    (hZ : IsCollisionFree Z) :
    exactCoulombDiscTransportTerm (EcS.ecsModSetup D) T N s t Z =
      exactCoulombDiscTransportTerm D T N s t Z := by
  unfold exactCoulombDiscTransportTerm softTransportDerivative
  simp only [ecu_S_eq_free D N Z hZ]
  rfl

/-- The terminal supremum of the discarded transport term agrees for the modified flow
at collision-free configurations. -/
lemma ecu_transportInnerSup_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N)
    (hZ : IsCollisionFree Z) :
    exactCoulombDiscTransportInnerSup (EcS.ecsModSetup D) T N s Z =
      exactCoulombDiscTransportInnerSup D T N s Z := by
  unfold exactCoulombDiscTransportInnerSup
  simp only [ecu_transportTerm_eq D T N s _ Z hZ]

/-- The discarded quadratic part does not involve the flow: it agrees for the modified
flow at every configuration. -/
lemma ecu_quadInnerSup_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) (s : ℝ) (Z : Config N) :
    exactCoulombDiscQuadraticInnerSup (EcS.ecsModSetup D) T N s Z =
      exactCoulombDiscQuadraticInnerSup D T N s Z := rfl

/-- **Transfer of the non-pairing bound (task 3).** The non-pairing bound for `D`
implies the one for the modified setup `ecsModSetup D`: the integrands agree on
collision-free configurations, and the product law charges no collision set. -/
theorem ecu_hRes_transfer {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (hRes : ExactCoulombDiscNonPairingBound D T) :
    ExactCoulombDiscNonPairingBound (EcS.ecsModSetup D) T := by
  obtain ⟨C, k, hC, hev⟩ := hRes
  refine ⟨C, k, hC, ?_⟩
  filter_upwards [hev] with N hN
  intro s hs
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hN s hs)
  have hsT : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have hnull := soft_productLaw_collisionSet_eq_zero D.base.limiting hsT N
  filter_upwards [compl_mem_ae_iff.mpr hnull] with Z hZ
  have hfree : IsCollisionFree Z := (EcS.ecs_mem_collisionSet_iff Z).1 hZ
  rw [ecu_transportInnerSup_eq D T N s Z hfree, ecu_quadInnerSup_eq D T N s Z]

end RieszChaos.ProofsB
