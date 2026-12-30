module

public import RieszChaos.ProofsB.EcTAB
public import RieszChaos.ProofsB.EcTPath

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
/-- Along a collision-free trajectory, the pair kernel of two particles
`r ↦ Pkernel N r t (Φ r (Z r i)) (Φ r (Z r j))` has the derivative given by the chain rule. -/
lemma ect_pair_hasDerivWithinAt (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {t : ℝ} (ht : t ∈ softTimeInterval T0) {Z0 : Config N} (hZ0 : IsCollisionFree Z0)
    (i j : Fin N) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    HasDerivWithinAt (fun r : ℝ => D.ops.Pkernel N r t (D.Φ 0 r (D.S N r Z0 i))
        (D.Φ 0 r (D.S N r Z0 j)))
      (ect_Aform D hN t (s, (D.S N s Z0 i, D.S N s Z0 j)) +
        fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
          (ect_F3 D (s, (D.S N s Z0 i, D.S N s Z0 j)))
          (fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
            (s, (D.S N s Z0 i, D.S N s Z0 j))
            (0, (rieszParticleField 2 (D.S N s Z0) i, rieszParticleField 2 (D.S N s Z0) j))))
      (softTimeInterval T0) s := by
  have hZ := (D.flow N).deriv s Z0 hZ0
  have hγ : HasDerivWithinAt (fun r : ℝ => (D.S N r Z0 i, D.S N r Z0 j))
      (rieszParticleField 2 (D.S N s Z0) i, rieszParticleField 2 (D.S N s Z0) j)
      (softTimeInterval T0) s :=
    ((hasDerivAt_pi.mp hZ i).prodMk (hasDerivAt_pi.mp hZ j)).hasDerivWithinAt
  have hP := ect_P_hasFDerivAt D hN hs ht (D.S N s Z0 i, D.S N s Z0 j)
  have hch := ect_chain_hasDerivWithinAt (P := fun r e => D.ops.Pkernel N r t (D.Φ 0 r e.1)
      (D.Φ 0 r e.2)) (A := fun u e => ect_Aform D hN t (u, e)) (I := softTimeInterval T0)
      (γ := fun r : ℝ => (D.S N r Z0 i, D.S N r Z0 j))
      (convex_Icc _ _) hs
      (fun e u hu => ect_Aform_hasDerivWithinAt D hT0 hN ht hu e.1 e.2)
      (ect_Aform_contOn D hT0 hN ht _ ⟨hs, mem_univ _⟩) hP hγ
  have hBv : ((fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
        (ect_F3 D (s, (D.S N s Z0 i, D.S N s Z0 j)))).comp
      (fderiv ℝ (fun w : Phase × Phase => ect_F3 D (s, w)) (D.S N s Z0 i, D.S N s Z0 j)))
      (rieszParticleField 2 (D.S N s Z0) i, rieszParticleField 2 (D.S N s Z0) j) =
      fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
          (ect_F3 D (s, (D.S N s Z0 i, D.S N s Z0 j)))
          (fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
            (s, (D.S N s Z0 i, D.S N s Z0 j))
            (0, (rieszParticleField 2 (D.S N s Z0) i, rieszParticleField 2 (D.S N s Z0) j))) := by
    rw [ContinuousLinearMap.comp_apply, ect_space_deriv_eq (ect_F3_contDiffOn D) hs]
  rw [hBv] at hch
  exact hch

end RieszChaos.ProofsB
