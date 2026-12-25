module

public import RieszChaos.ProofsB.EcUCalc
public import RieszChaos.ProofsB.EcTFTC
public import RieszChaos.ProofsB.EcSPhysGrad
public import RieszChaos.ProofsB.M3DiscardedCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Pair-level chain rule: the `ect_Aform` plus the phase part of the pair derivative
equals the horizon-`T` derivative of the physical kernel plus its phase derivative in
the direction `(w,w')`. -/
lemma ecu_pair_value (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hTT0 : T ≤ T0) {t s : ℝ}
    (ht : t ∈ softTimeInterval T0) (hs : s ∈ Set.Icc (0 : ℝ) T) (z z' w w' : Phase) :
    ect_Aform D hN t (s, (z, z')) +
        fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
          (ect_F3 D (s, (z, z')))
          (fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
            (s, (z, z')) (0, (w, w'))) =
      derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r z z')
          (softTimeInterval T) s +
        fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
          (z, z') (w, w') := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hTT0⟩
  have hD := EcS.ecs_derivWithin_physKernel_eq D hN hTpos hTT0 hs ht z z'
  have hF3 := ecu_fderivWithin_F3_time D hT0 hs0 (z, z')
  dsimp only at hF3
  rw [ecu_fderiv_phys_chain D hT0 hs0 ht z z' w w', hD]
  unfold ect_Aform
  dsimp only
  rw [hF3]
  congr 1

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Free-configuration identity.** At a collision-free configuration `Z`, the exact
transported derivative of the pair average is the sum over pairs of the horizon
derivative of the physical kernel plus its phase derivative along the phase velocity
`rieszParticleField 2 Z`. -/
lemma ecu_softTD_free (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hTT0 : T ≤ T0) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {Z : Config N} (hZ : IsCollisionFree Z) :
    softTransportDerivative T (D.S N)
        (fun r Z => pairKernelAverage
          (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s +
            fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
              (Z i, Z j) (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
        else 0 := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hTT0⟩
  obtain ⟨Z0, hZ0def⟩ : ∃ Z0 : Config N, Z0 = D.S N (-s) Z := ⟨_, rfl⟩
  have hZ0 : IsCollisionFree Z0 := by
    rw [hZ0def]; exact (D.flow N).preserves_collisionFree (-s) Z hZ
  have hSZ : D.S N s Z0 = Z := by
    have h1 := (D.flow N).flow_add s (-s) Z hZ
    rw [show s + -s = 0 by ring, (D.flow N).zero] at h1
    rw [hZ0def]
    exact h1.symm
  have hshift : ∀ r : ℝ, D.S N (r - s) Z = D.S N r Z0 := by
    intro r
    rw [hZ0def, ← (D.flow N).flow_add r (-s) Z hZ, sub_eq_add_neg]
  have hPair : ∀ i j : Fin N, HasDerivWithinAt
      (fun r : ℝ => if i < j then D.ops.Pkernel N r t (D.Φ 0 r (D.S N r Z0 i))
          (D.Φ 0 r (D.S N r Z0 j)) else 0)
      (if i < j then
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s +
            fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
              (Z i, Z j) (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
        else 0)
      (softTimeInterval T) s := by
    intro i j
    by_cases hij : i < j
    · simp only [if_pos hij]
      have h := (ect_pair_hasDerivWithinAt D hT0 hN ht hZ0 i j hs0).mono
        (Icc_subset_Icc_right hTT0)
      rw [hSZ] at h
      rw [ecu_pair_value D hT0 hN hTpos hTT0 ht hs (Z i) (Z j)
        (rieszParticleField 2 Z i) (rieszParticleField 2 Z j)] at h
      exact h
    · simp only [if_neg hij]
      exact hasDerivWithinAt_const _ _ _
  have inner : ∀ i : Fin N, HasDerivWithinAt
      (fun r : ℝ => ∑ j : Fin N, if i < j then D.ops.Pkernel N r t (D.Φ 0 r (D.S N r Z0 i))
          (D.Φ 0 r (D.S N r Z0 j)) else 0)
      (∑ j : Fin N, if i < j then
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s +
            fderiv ℝ (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2)
              (Z i, Z j) (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
        else 0)
      (softTimeInterval T) s := by
    intro i
    have h := HasDerivWithinAt.sum (u := Finset.univ) (fun j _ => hPair i j)
    simp only [Finset.sum_fn] at h
    exact h
  have hsum := HasDerivWithinAt.sum (u := Finset.univ) (fun i _ => inner i)
  simp only [Finset.sum_fn] at hsum
  have hD := hsum.const_mul ((N : ℝ)⁻¹)
  unfold softTransportDerivative
  simp only [hshift]
  refine (hD.derivWithin (uniqueDiffOn_Icc hTpos s hs)).trans ?_
  rfl

end RieszChaos.ProofsB
