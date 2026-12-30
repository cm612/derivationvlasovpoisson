module

public import RieszChaos.ProofsB.E4Disc.AlgebraBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma rieszAcceleration_eq_smul_rawAccOf {N : ℕ} (Z : Config N) (i : Fin N) :
    rieszAcceleration 2 Z i = (N : ℝ)⁻¹ • rawAccOf rieszForceKernel Z i := rfl

lemma regularisedAcceleration_eq_smul_rawAccOf {N : ℕ} (Z : Config N) (i : Fin N) (a : ℝ) :
    regularisedAcceleration χ a Z i =
      (N : ℝ)⁻¹ • rawAccOf (truncatedForceKernel χ a) Z i := rfl

/-- On a collision-free configuration the discarded transport term is the
force functional of the discarded force kernel `K - K^a` applied to the
physical backward kernel. -/
theorem exactCoulombDiscTransportTerm_eq_forceTermOf
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ softTimeInterval T0)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    exactCoulombDiscTransportTerm D T N s t Z =
      forceTermOf (discardedForceKernel χ (exactTruncationScale N))
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') Z := by
  let P : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t s z z'
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have hPcd : ContDiff ℝ 1 (fun p : Phase × Phase => P p.1 p.2) :=
    contDiff_physKernel_phase (N := N) D hs0 ht
  have hPdiff : Differentiable ℝ (fun p : Phase × Phase => P p.1 p.2) :=
    hPcd.differentiable one_ne_zero
  have hPsym : ∀ z z', P z z' = P z' z := by
    intro z z'
    unfold P exactCoulombPhysicalKernel
    exact D.ops.Pkernel_symmetric N s hs0 t ht (D.Φ 0 s z) (D.Φ 0 s z')
  have hsel : softTransportDerivative T (D.S N)
      (fun r Z => pairKernelAverage
        (fun z z' : Phase => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) Z) s Z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s +
            fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (Z i, Z j)
              (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
        else 0 :=
    ecu_softTD_free D D.base.hT0 hN hTpos hT ht hs hZ
  have hsub : exactCoulombDiscTransportTerm D T N s t Z =
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (Z i, Z j)
              (rieszParticleField 2 Z i, rieszParticleField 2 Z j) -
            pairKernelPositionDerivFirst P (Z i) (Z j) (configVelocity Z i) -
            pairKernelPositionDerivSecond P (Z i) (Z j) (configVelocity Z j)
        else 0) -
      exactCoulombTruncatedForceTerm D N s t Z := by
    unfold exactCoulombDiscTransportTerm exactCoulombTruncatedTransportOperator
      exactCoulombFreeTransportTerm
    rw [hsel]
    have hident : ∀ i j : Fin N,
        (if i < j then
            derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
                (softTimeInterval T) s +
              fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (Z i, Z j)
                (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
          else 0) -
          (if i < j then
            derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
                (softTimeInterval T) s +
              pairKernelPositionDerivFirst P (Z i) (Z j) (configVelocity Z i) +
              pairKernelPositionDerivSecond P (Z i) (Z j) (configVelocity Z j)
          else 0) =
        if i < j then
          fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (Z i, Z j)
              (rieszParticleField 2 Z i, rieszParticleField 2 Z j) -
            pairKernelPositionDerivFirst P (Z i) (Z j) (configVelocity Z i) -
            pairKernelPositionDerivSecond P (Z i) (Z j) (configVelocity Z j)
        else 0 := by
      intro i j
      by_cases hij : i < j
      · simp only [hij, ite_true]; ring
      · simp [hij]
    have hsum : (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
          if i < j then
            derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
                (softTimeInterval T) s +
              fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (Z i, Z j)
                (rieszParticleField 2 Z i, rieszParticleField 2 Z j)
          else 0) -
        (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
          if i < j then
            derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
                (softTimeInterval T) s +
              pairKernelPositionDerivFirst P (Z i) (Z j) (configVelocity Z i) +
              pairKernelPositionDerivSecond P (Z i) (Z j) (configVelocity Z j)
          else 0) =
        (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N,
          if i < j then
            fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (Z i, Z j)
                (rieszParticleField 2 Z i, rieszParticleField 2 Z j) -
              pairKernelPositionDerivFirst P (Z i) (Z j) (configVelocity Z i) -
              pairKernelPositionDerivSecond P (Z i) (Z j) (configVelocity Z j)
          else 0) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      exact hident i j
    rw [← hsum]
    ring
  rw [hsub]
  have hsubterm : forceTermOf (discardedForceKernel χ (exactTruncationScale N)) P Z =
      forceTermOf rieszForceKernel P Z -
        forceTermOf (truncatedForceKernel χ (exactTruncationScale N)) P Z := by
    unfold discardedForceKernel
    exact forceTermOf_sub _ _ P Z
  rw [hsubterm]
  have hforce := forceTermOf_truncatedForceKernel (D := D) (N := N) (s := s) (t := t) hs0 ht Z
  rw [← hforce]
  congr 1
  -- Now identify the derivative difference with the exact force functional.
  have hirection : ∀ i j : Fin N,
      (if i < j then
        fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (Z i, Z j)
            (rieszParticleField 2 Z i, rieszParticleField 2 Z j) -
          pairKernelPositionDerivFirst P (Z i) (Z j) (configVelocity Z i) -
          pairKernelPositionDerivSecond P (Z i) (Z j) (configVelocity Z j)
        else 0) =
      if i < j then
        pairKernelVelocityDerivFirst P (Z i) (Z j) (rieszAcceleration 2 Z i) +
          pairKernelVelocityDerivSecond P (Z i) (Z j) (rieszAcceleration 2 Z j)
      else 0 := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true]
      have hdir : (rieszParticleField 2 Z i, rieszParticleField 2 Z j) =
          ((phasePositionTangent (configVelocity Z i) +
              phaseVelocityTangent (rieszAcceleration 2 Z i),
            phasePositionTangent (configVelocity Z j) +
              phaseVelocityTangent (rieszAcceleration 2 Z j)) : Phase × Phase) := by
        rw [tangent_add_eq, tangent_add_eq]
        rfl
      rw [hdir]
      have hd := fderiv_pair_direction_decomp (P := P) (z := Z i) (z' := Z j)
        (hPdiff (Z i, Z j)) (configVelocity Z i) (rieszAcceleration 2 Z i)
        (configVelocity Z j) (rieszAcceleration 2 Z j)
      rw [hd]
      ring
    · simp [hij]
  have hsum_eq : ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then
          fderiv ℝ (fun p : Phase × Phase => P p.1 p.2) (Z i, Z j)
              (rieszParticleField 2 Z i, rieszParticleField 2 Z j) -
            pairKernelPositionDerivFirst P (Z i) (Z j) (configVelocity Z i) -
            pairKernelPositionDerivSecond P (Z i) (Z j) (configVelocity Z j)
        else 0) =
      forceTermOf rieszForceKernel P Z := by
    unfold forceTermOf
    congr 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hirection i j]
    by_cases hij : i < j
    · simp only [hij, ite_true, rieszAcceleration_eq_smul_rawAccOf]
    · simp [hij]
  exact hsum_eq

end RieszChaos.ProofsB.E4Disc
