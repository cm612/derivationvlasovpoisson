module

public import RieszChaos.ProofsB.E4Disc.AlgebraRepeated

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RieszChaos.ProofsB.E4Disc

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma ae_isCollisionFree_productLaw (D : ExactCoulombSetup σ T0 χ f) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (N : ℕ) :
    ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z := by
  have hfs : Measurable (f s) :=
    (D.base.limiting.regularity.slice_contDiff s hs).continuous.measurable
  have hnull : productLaw f s N (collisionSet N) = 0 :=
    productMeasure_collisionSet_eq_zero hfs N
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro Z hZ
  simp only [Set.mem_setOf_eq] at hZ
  by_contra h
  exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr h)

/-- On a collision-free configuration the discarded transport term splits into
the repeated-pair and distinct-triple sums of `beG` of the physical kernel
against the discarded force kernel `K - K^a`. -/
theorem exactCoulombDiscTransportTerm_eq_repeated_add_triple
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ softTimeInterval T0)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    exactCoulombDiscTransportTerm D T N s t Z =
      forceRepeatedPairSum
          (beG (fun z z' => exactCoulombPhysicalKernel D N t s z z'))
          (discardedForceKernel χ (exactTruncationScale N)) N Z +
        tripleDotSum
          (beG (fun z z' => exactCoulombPhysicalKernel D N t s z z'))
          (discardedForceKernel χ (exactTruncationScale N)) N Z := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  rw [exactCoulombDiscTransportTerm_eq_forceTermOf D (by omega) hTpos hT hs ht hZ]
  refine forceTermOf_eq_repeated_add_triple (N := N) hN Z _
    (fun z z' => exactCoulombPhysicalKernel D N t s z z') ?_ ?_
  · exact (contDiff_physKernel_phase (N := N) D hs0 ht).differentiable one_ne_zero
  · intro z z'
    unfold exactCoulombPhysicalKernel
    exact D.ops.Pkernel_symmetric N s hs0 t ht (D.Φ 0 s z) (D.Φ 0 s z')

end RieszChaos.ProofsB.E4Disc
