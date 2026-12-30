module

public import RieszChaos.ProofsB.EcSTransfer
public import RieszChaos.ProofsB.EcUFlow
public import RieszChaos.ProofsB.EcSCont
public import RieszChaos.ProofsB.ECTruncMeas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Transport part of the discarded error for the modified flow

For the modified setup `D' = EcS.ecsModSetup D` the flow is frozen on the collision set.
We record the transport derivative `softTransportDerivative` in both cases and its
continuity in the terminal time `t` and measurability in `Z`. -/

/-- Measurability of the Riesz kernel (Borel, `0 ↦ 0`). -/
lemma ecv_measurable_rieszKernel (α : ℝ) : Measurable (rieszKernel α) := by
  unfold rieszKernel
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_singleton (0 : Pos)
  · exact (measurable_norm.pow_const _).smul measurable_id

/-- Measurability of the Riesz acceleration in the configuration. -/
lemma ecv_measurable_rieszAcceleration {N : ℕ} (α : ℝ) (i : Fin N) :
    Measurable (fun Z : Config N => rieszAcceleration α Z i) := by
  unfold rieszAcceleration
  have hsum : Measurable (fun Z : Config N =>
      ∑ j ∈ Finset.univ.erase i, rieszKernel α (configPosition Z i - configPosition Z j)) := by
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    have hpos : Measurable (fun Z : Config N =>
        configPosition Z i - configPosition Z j) :=
      (measurable_configPosition_coord i).sub (measurable_configPosition_coord j)
    exact (ecv_measurable_rieszKernel α).comp hpos
  exact hsum.const_smul (N : ℝ)⁻¹

/-- Measurability of the particle vector field `(v_i, a_i)` in the configuration. -/
lemma ecv_measurable_rieszPF {N : ℕ} (α : ℝ) (i : Fin N) :
    Measurable (fun Z : Config N => rieszParticleField α Z i) := by
  unfold rieszParticleField
  exact (measurable_configVelocity_coord i).prodMk (ecv_measurable_rieszAcceleration α i)

/-- The derivative in the initial time of the physical kernel, as a `derivWithin`, is
continuous in the terminal time on `[s, T]`. -/
lemma ecv_derivWithin_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) (z z' : Phase) :
    ContinuousOn (fun t : ℝ =>
      derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r z z')
        (softTimeInterval T) s) (Set.Icc s T) := by
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  refine ContinuousOn.congr ((EcS.ecs_physKernel_formula_cont_t D hN hs0 z z').mono hsoft) ?_
  intro t ht
  exact EcS.ecs_derivWithin_physKernel_eq D hN hTpos hT hsT (hsoft ht) z z'

/-- The transport derivative of the modified setup at a non-free configuration: the flow is
frozen, so only the `r`-derivative of the physical kernel survives. -/
lemma ecv_softTD_nonfree {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hTT0 : T ≤ T0) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} (hZ : ¬ IsCollisionFree Z) :
    softTransportDerivative T ((EcS.ecsModSetup D).S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s else 0 := by
  have hS : ∀ r : ℝ, (EcS.ecsModSetup D).S N r Z = Z := by
    intro r
    simp [EcS.ecsModSetup, EcS.ecsModFlow, hZ]
  have hsub : softTimeInterval T ⊆ softTimeInterval T0 :=
    fun r hr => ⟨hr.1, hr.2.trans hTT0⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hTT0⟩
  have hder : ∀ i j : Fin N, HasDerivWithinAt
      (fun r : ℝ => if i < j then D.ops.Pkernel N r t (D.Φ 0 r (Z i)) (D.Φ 0 r (Z j)) else 0)
      (if i < j then derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s else 0)
      (softTimeInterval T) s := by
    intro i j
    by_cases hij : i < j
    · simp only [if_pos hij]
      have hF := (EcS.ecs_physKernel_hasDerivWithinAt_formula D hN ht hs0 (Z i) (Z j)).mono hsub
      have hdiff : DifferentiableWithinAt ℝ
          (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s := hF.differentiableWithinAt
      exact hdiff.hasDerivWithinAt
    · simp only [if_neg hij]
      exact hasDerivWithinAt_const _ _ _
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) (fun i _ =>
    HasDerivWithinAt.sum (u := Finset.univ) (fun j _ => hder i j))
  simp only [Finset.sum_fn] at hsum
  have hD := hsum.const_mul ((N : ℝ)⁻¹)
  unfold softTransportDerivative
  simp only [hS]
  unfold pairKernelAverage
  exact hD.derivWithin (uniqueDiffOn_Icc hTpos s hs)

/-- Continuity in the terminal time of the transport derivative at a free configuration. -/
lemma ecv_softTD_cont_free {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hTT0 : T ≤ T0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} (hZ : IsCollisionFree Z) :
    ContinuousOn (fun t : ℝ =>
      softTransportDerivative T ((EcS.ecsModSetup D).S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z)
      (Set.Icc s T) := by
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hs.1 ht.1, le_trans ht.2 hTT0⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hTT0⟩
  refine ContinuousOn.congr (f := fun t : ℝ =>
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s +
            fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
              (Z i, Z j) (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
        else 0) ?_ ?_
  · refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => EcS.ecs_ite_cont (fun _ => ?_))
    refine ContinuousOn.add ?_ ?_
    · exact ecv_derivWithin_cont D hN hTpos hTT0 hs (Z i) (Z j)
    · exact ((EcS.ecs_physP_fderiv_cont_t D hN hs0 (Z i, Z j)
        (rieszParticleField 2 Z i, rieszParticleField 2 Z j)).mono hsoft)
  · intro t ht
    exact ecu_softTD_free (EcS.ecsModSetup D) hT0 hN hTpos hTT0 (hsoft ht) hs hZ

/-- Continuity in the terminal time of the transport derivative at a non-free configuration. -/
lemma ecv_softTD_cont_nonfree {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hTT0 : T ≤ T0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} (hZ : ¬ IsCollisionFree Z) :
    ContinuousOn (fun t : ℝ =>
      softTransportDerivative T ((EcS.ecsModSetup D).S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z)
      (Set.Icc s T) := by
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hs.1 ht.1, le_trans ht.2 hTT0⟩
  refine ContinuousOn.congr (f := fun t : ℝ =>
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s else 0) ?_ ?_
  · refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => EcS.ecs_ite_cont (fun _ => ?_))
    exact ecv_derivWithin_cont D hN hTpos hTT0 hs (Z i) (Z j)
  · intro t ht
    exact ecv_softTD_nonfree D hT0 hN hTpos hTT0 (hsoft ht) hs hZ

/-- Continuity in the terminal time of the transport derivative of the modified setup,
for every configuration. -/
lemma ecv_softTD_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hTT0 : T ≤ T0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    ContinuousOn (fun t : ℝ =>
      softTransportDerivative T ((EcS.ecsModSetup D).S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z)
      (Set.Icc s T) := by
  by_cases hZ : IsCollisionFree Z
  · exact ecv_softTD_cont_free D hT0 hN hTpos hTT0 hs hZ
  · exact ecv_softTD_cont_nonfree D hT0 hN hTpos hTT0 hs hZ

/-- Measurability in `Z` of the free-part pieces: the `r`-derivative of the physical kernel
together with the transport of the pair by the particle field. -/
lemma ecv_measurable_pairTerm {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T s t : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hsT : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ softTimeInterval T0) (i j : Fin N) :
    Measurable (fun Z : Config N =>
      if i < j then
        derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
            (softTimeInterval T) s +
          fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
            (Z i, Z j) (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
      else 0) := by
  by_cases hij : i < j
  · simp only [if_pos hij]
    have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
    have hPcd : ContDiff ℝ 1 (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs0 t ht).comp
        (((EcS.ecs_slice_contDiff D hs0).comp contDiff_fst).prodMk
          ((EcS.ecs_slice_contDiff D hs0).comp contDiff_snd))
    have hv : Measurable (fun Z : Config N =>
        (rieszParticleField 2 Z i, rieszParticleField 2 Z j)) :=
      (ecv_measurable_rieszPF 2 i).prodMk (ecv_measurable_rieszPF 2 j)
    exact (measurable_derivWithin_physKernel D hN hTpos hT hsT ht i j).add
      (measurable_fderiv_apply_pair hPcd hv i j)
  · simp only [if_neg hij]
    exact measurable_const

/-- Measurability in `Z` of the derivative-only pair terms (the frozen-flow formula). -/
lemma ecv_measurable_derivTerm {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T s t : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hsT : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ softTimeInterval T0) (i j : Fin N) :
    Measurable (fun Z : Config N =>
      if i < j then
        derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s
      else 0) := by
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact measurable_derivWithin_physKernel D hN hTpos hT hsT ht i j
  · simp only [if_neg hij]
    exact measurable_const

/-- Measurability in the configuration of the transport derivative of the modified setup. -/
lemma ecv_softTD_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N =>
      softTransportDerivative T ((EcS.ecsModSetup D).S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z) := by
  classical
  have hA : Measurable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      if i < j then
        derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
            (softTimeInterval T) s +
          fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
            (Z i, Z j) (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
      else 0) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ecv_measurable_pairTerm D hN hTpos hT hsT ht i j)
  have hB : Measurable (fun Z : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      if i < j then
        derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s
      else 0) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ecv_measurable_derivTerm D hN hTpos hT hsT ht i j)
  have hs0 : s ∈ Set.Icc (0 : ℝ) T := hsT
  have key : (fun Z : Config N =>
      softTransportDerivative T ((EcS.ecsModSetup D).S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z) =
      fun Z : Config N => if IsCollisionFree Z then
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          if i < j then
            derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
                (softTimeInterval T) s +
              fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
                (Z i, Z j) (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
          else 0
      else (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
            (softTimeInterval T) s
        else 0 := by
    funext Z
    by_cases hZ : IsCollisionFree Z
    · rw [if_pos hZ]
      exact ecu_softTD_free (EcS.ecsModSetup D) (D.base.hT0) hN hTpos hT ht hsT hZ
    · rw [if_neg hZ]
      exact ecv_softTD_nonfree D D.base.hT0 hN hTpos hT ht hsT hZ
  rw [key]
  exact Measurable.ite (EcS.ecs_measurableSet_free N) hA hB

end RieszChaos.ProofsB
