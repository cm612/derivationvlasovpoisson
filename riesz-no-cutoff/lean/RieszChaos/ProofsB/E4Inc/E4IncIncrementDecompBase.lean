module

public import RieszChaos.ProofsB.E4Inc.E4IncForceBridge
public import RieszChaos.ProofsB.E3.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}


/-- The physical-variable (time-`s`) representative of the backward increment
kernel `Q = P_{s,t'} - P_{s,t}` of TeX 3140/3165. -/
noncomputable def physIncrementKernel
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ) :
    Phase → Phase → ℝ :=
  fun z z' => qKernelD D N s t t' (D.Φ 0 s z) (D.Φ 0 s z')

lemma physIncrementKernel_eq_sub
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ) (z z' : Phase) :
    physIncrementKernel D N s t t' z z' =
      exactCoulombPhysicalKernel D N t' s z z' -
        exactCoulombPhysicalKernel D N t s z z' := rfl

lemma physIncrementKernel_symm
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    physIncrementKernel D N s t t' z z' =
      physIncrementKernel D N s t t' z' z := by
  unfold physIncrementKernel qKernelD
  rw [D.ops.Pkernel_symmetric N s hs t' ht', D.ops.Pkernel_symmetric N s hs t ht]

/-- The explicit free-transport increment: the difference of the initial-time
derivatives of the physical kernels plus the position-derivative part of
`Q = P_{s,t'} - P_{s,t}`. -/
noncomputable def exactCoulombFreeTransportTermIncrement
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) (N : ℕ) (s t t' : ℝ)
    (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then
      derivWithin (fun r : ℝ =>
          exactCoulombPhysicalKernel D N t' r (Z i) (Z j) -
            exactCoulombPhysicalKernel D N t r (Z i) (Z j))
        (softTimeInterval T) s +
        pairKernelPositionDerivFirst (physIncrementKernel D N s t t')
          (Z i) (Z j) (configVelocity Z i) +
        pairKernelPositionDerivSecond (physIncrementKernel D N s t t')
          (Z i) (Z j) (configVelocity Z j)
    else 0

private lemma pairKernelPositionDerivFirst_phys_sub
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) (w : Pos) :
    pairKernelPositionDerivFirst
        (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z') z z' w -
      pairKernelPositionDerivFirst
        (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z') z z' w =
      pairKernelPositionDerivFirst (physIncrementKernel D N s t t') z z' w := by
  let P₁ : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t' s z z'
  let P₂ : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t s z z'
  have hP₁d : Differentiable ℝ (fun p : Phase × Phase => P₁ p.1 p.2) :=
    (contDiff_physKernel_phase D hs ht').differentiable one_ne_zero
  have hP₂d : Differentiable ℝ (fun p : Phase × Phase => P₂ p.1 p.2) :=
    (contDiff_physKernel_phase D hs ht).differentiable one_ne_zero
  have hfd := fderiv_pair_sub_apply (P₁ := P₁) (P₂ := P₂) (x := (z, z'))
    (d := (phasePositionTangent w, (0 : Phase))) hP₁d.differentiableAt hP₂d.differentiableAt
  unfold pairKernelPositionDerivFirst
  have hfun : (fun p : Phase × Phase => (fun a b : Phase => P₁ a b - P₂ a b) p.1 p.2) =
      fun p : Phase × Phase => physIncrementKernel D N s t t' p.1 p.2 := by
    funext p
    rfl
  rw [← hfun]
  exact hfd.symm

private lemma pairKernelPositionDerivSecond_phys_sub
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {s t t' : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) (w : Pos) :
    pairKernelPositionDerivSecond
        (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z') z z' w -
      pairKernelPositionDerivSecond
        (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z') z z' w =
      pairKernelPositionDerivSecond (physIncrementKernel D N s t t') z z' w := by
  let P₁ : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t' s z z'
  let P₂ : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t s z z'
  have hP₁d : Differentiable ℝ (fun p : Phase × Phase => P₁ p.1 p.2) :=
    (contDiff_physKernel_phase D hs ht').differentiable one_ne_zero
  have hP₂d : Differentiable ℝ (fun p : Phase × Phase => P₂ p.1 p.2) :=
    (contDiff_physKernel_phase D hs ht).differentiable one_ne_zero
  have hfd := fderiv_pair_sub_apply (P₁ := P₁) (P₂ := P₂) (x := (z, z'))
    (d := ((0 : Phase), phasePositionTangent w)) hP₁d.differentiableAt hP₂d.differentiableAt
  unfold pairKernelPositionDerivSecond
  have hfun : (fun p : Phase × Phase => (fun a b : Phase => P₁ a b - P₂ a b) p.1 p.2) =
      fun p : Phase × Phase => physIncrementKernel D N s t t' p.1 p.2 := by
    funext p
    rfl
  rw [← hfun]
  exact hfd.symm

lemma exactCoulombFreeTransportTerm_sub
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    (Z : Config N) :
    exactCoulombFreeTransportTerm D T N s t' Z -
        exactCoulombFreeTransportTerm D T N s t Z =
      exactCoulombFreeTransportTermIncrement D T N s t t' Z := by
  have hT0 : 0 ≤ T0 := le_trans hTpos.le hT
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans (le_trans ht.2 hT) le_rfl⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans (le_trans ht'.2 hT) le_rfl⟩
  have htsub : softTimeInterval T ⊆ softTimeInterval T0 := by
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hT⟩
  have hterm : ∀ i j : Fin N,
      ((if i < j then
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t' r (Z i) (Z j))
              (softTimeInterval T) s +
            pairKernelPositionDerivFirst
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z')
              (Z i) (Z j) (configVelocity Z i) +
            pairKernelPositionDerivSecond
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z')
              (Z i) (Z j) (configVelocity Z j)
        else 0) -
        (if i < j then
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s +
            pairKernelPositionDerivFirst
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z')
              (Z i) (Z j) (configVelocity Z i) +
            pairKernelPositionDerivSecond
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z')
              (Z i) (Z j) (configVelocity Z j)
        else 0)) =
      (if i < j then
        derivWithin (fun r : ℝ =>
            exactCoulombPhysicalKernel D N t' r (Z i) (Z j) -
              exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s +
          pairKernelPositionDerivFirst (physIncrementKernel D N s t t')
            (Z i) (Z j) (configVelocity Z i) +
          pairKernelPositionDerivSecond (physIncrementKernel D N s t t')
            (Z i) (Z j) (configVelocity Z j)
      else 0) := by
    intro i j
    by_cases hij : i < j
    · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hij]
      have hderiv₁ : DifferentiableWithinAt ℝ
          (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s := by
        obtain ⟨L, hL⟩ := physicalKernel_hasDerivWithinAt D hN ht0 hs0 (Z i) (Z j)
        exact (hL.mono htsub).differentiableWithinAt
      have hderiv₂ : DifferentiableWithinAt ℝ
          (fun r : ℝ => exactCoulombPhysicalKernel D N t' r (Z i) (Z j))
          (softTimeInterval T) s := by
        obtain ⟨L, hL⟩ := physicalKernel_hasDerivWithinAt D hN ht'0 hs0 (Z i) (Z j)
        exact (hL.mono htsub).differentiableWithinAt
      have hderiv := derivWithin_sub hderiv₂ hderiv₁
      have hderiv' : derivWithin (fun r : ℝ =>
            exactCoulombPhysicalKernel D N t' r (Z i) (Z j) -
              exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s =
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t' r (Z i) (Z j))
              (softTimeInterval T) s -
            derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s := hderiv
      have hpos1 := pairKernelPositionDerivFirst_phys_sub (N := N) D hs0 ht0 ht'0 (Z i) (Z j)
        (configVelocity Z i)
      have hpos2 := pairKernelPositionDerivSecond_phys_sub (N := N) D hs0 ht0 ht'0 (Z i) (Z j)
        (configVelocity Z j)
      have hsum :
          derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t' r (Z i) (Z j))
              (softTimeInterval T) s +
            pairKernelPositionDerivFirst
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z')
              (Z i) (Z j) (configVelocity Z i) +
            pairKernelPositionDerivSecond
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z')
              (Z i) (Z j) (configVelocity Z j) -
          (derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s +
            pairKernelPositionDerivFirst
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z')
              (Z i) (Z j) (configVelocity Z i) +
            pairKernelPositionDerivSecond
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z')
              (Z i) (Z j) (configVelocity Z j)) =
          (derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t' r (Z i) (Z j))
              (softTimeInterval T) s -
            derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
              (softTimeInterval T) s) +
          (pairKernelPositionDerivFirst
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z')
              (Z i) (Z j) (configVelocity Z i) -
            pairKernelPositionDerivFirst
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z')
              (Z i) (Z j) (configVelocity Z i)) +
          (pairKernelPositionDerivSecond
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t' s z z')
              (Z i) (Z j) (configVelocity Z j) -
            pairKernelPositionDerivSecond
              (fun z z' : Phase => exactCoulombPhysicalKernel D N t s z z')
              (Z i) (Z j) (configVelocity Z j)) := by ring
      rw [hsum, ← hderiv', hpos1, hpos2]
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij, sub_zero]
  unfold exactCoulombFreeTransportTerm exactCoulombFreeTransportTermIncrement
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact hterm i j

end RieszChaos.ProofsB.E4Inc
