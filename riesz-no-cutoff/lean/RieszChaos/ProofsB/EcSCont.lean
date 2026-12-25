module

public import RieszChaos.ProofsB.EcSQuadCont
public import RieszChaos.ProofsB.M2TruncatedL2Reduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB

/-- An `if i < j` guard preserves continuity on a set. -/
lemma ecs_ite_cont {S : Set ℝ} {N : ℕ} {X : ℝ → ℝ} {i j : Fin N}
    (h : i < j → ContinuousOn X S) :
    ContinuousOn (fun t => if i < j then X t else 0) S := by
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact h hij
  · simp only [if_neg hij]
    exact continuousOn_const

set_option maxHeartbeats 800000 in
/-- Continuity in the terminal time of the truncated quadratic pair average. -/
lemma ecs_quad_pair_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    ContinuousOn (fun t => pairKernelAverage
      (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) (Set.Icc s T) := by
  have := soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  have hK : ∀ x y : Phase, ContinuousOn
      (fun t => exactCoulombBackwardTruncatedQuadraticKernel D N s t x y) (Set.Icc s T) := by
    intro x y
    have hpr := (ecs_proj_cont D hN hs0 (D.Φ 0 s x) (D.Φ 0 s y)).mono hsoft
    refine hpr.congr ?_
    intro t ht
    exact exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D hT hN hsT
      ⟨le_trans hsT.1 ht.1, ht.2⟩ x y
  unfold pairKernelAverage
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ecs_ite_cont (fun _ => hK (Z i) (Z j)))

/-- Continuity of the free-transport part of the truncated transport operator in `t`. -/
lemma ecs_free_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    ContinuousOn (fun t => exactCoulombFreeTransportTerm D T N s t Z) (Set.Icc s T) := by
  have := soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  unfold exactCoulombFreeTransportTerm
  dsimp only
  unfold pairKernelPositionDerivFirst pairKernelPositionDerivSecond
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ecs_ite_cont (fun _ => ?_))
  refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
  · refine ContinuousOn.congr ((ecs_physKernel_formula_cont_t D hN hs0 (Z i) (Z j)).mono hsoft) ?_
    intro t ht
    exact ecs_derivWithin_physKernel_eq D hN hTpos hT hsT (hsoft ht) (Z i) (Z j)
  · exact ((ecs_physP_fderiv_cont_t D hN hs0 (Z i, Z j)
      (phasePositionTangent (configVelocity Z i), (0 : Phase))).mono hsoft)
  · exact ((ecs_physP_fderiv_cont_t D hN hs0 (Z i, Z j)
      ((0 : Phase), phasePositionTangent (configVelocity Z j))).mono hsoft)

/-- Continuity of the truncated-force part of the transport operator in `t`. -/
lemma ecs_force_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    ContinuousOn (fun t => exactCoulombTruncatedForceTerm D N s t Z) (Set.Icc s T) := by
  have := soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  unfold exactCoulombTruncatedForceTerm
  dsimp only
  unfold pairKernelVelocityDerivFirst pairKernelVelocityDerivSecond
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ecs_ite_cont (fun _ => ?_))
  refine ContinuousOn.add ?_ ?_
  · exact ((ecs_physP_fderiv_cont_t D hN hs0 (Z i, Z j)
      (phaseVelocityTangent (regularisedAcceleration χ (exactTruncationScale N) Z i), (0 : Phase))).mono hsoft)
  · exact ((ecs_physP_fderiv_cont_t D hN hs0 (Z i, Z j)
      ((0 : Phase), phaseVelocityTangent (regularisedAcceleration χ (exactTruncationScale N) Z j))).mono hsoft)

/-- **Task (2)**: continuity of the truncated exact-Coulomb backward error in the
terminal time, for all eventually large `N`. -/
theorem ecs_hCont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombTruncatedContinuity D T := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro s hsT Z
  have := soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  unfold exactCoulombBackwardErrorTruncated exactCoulombTruncatedTransportOperator
  refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_) ?_) ?_
  · exact ecs_free_cont D hTpos hT hN hsT Z
  · exact ecs_force_cont D hT hN hsT Z
  · exact continuousOn_const
  · exact (ecs_kernelPairing_cont D hN hs0).mono hsoft
  · exact ecs_quad_pair_cont D hTpos hT hN hsT Z

end RieszChaos.ProofsB.EcS
