module

public import RieszChaos.Loss.GaussianPathLossInputs
public import RieszChaos.Loss.PathLossGaussianSupport
public import RieszChaos.Proofs.EnergySepSharp

/-!
# From the initial-energy tail to the frozen separation event

If the initial iid configuration has energy at most `N²` with probability
`1 - O(1/N)`, then the `N^{-3}` separation event of
`GaussianSeparationEvent` holds on the same high-probability set (the
collision set is null under the initial product law).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace RieszChaos

lemma gaussianSeparationEvent_of_initialEnergyTail {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (tStar : ℝ)
    (hE : GaussianInitialEnergyTail (f := f)) :
    GaussianSeparationEvent (f := f) tStar := by
  obtain ⟨C, hC0, hE⟩ := hE
  refine ⟨C, hC0, ?_⟩
  intro S hS N hN t ht0 htStar
  let μ := initialProductLaw (f 0) N
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  let bad : Set (Config N) :=
    {Z0 : Config N | ∃ s : ℝ, s ∈ Set.Icc 0 t ∧
      ¬ minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)}
  have hsub : bad ⊆ collisionSet N ∪
      {Z0 : Config N | (N : ℝ) ^ 2 < ProofsB.rieszEnergy 2 N Z0} := by
    intro Z0 hZ0
    by_cases hcoll : Z0 ∈ collisionSet N
    · exact Or.inl hcoll
    · right
      have hfree : IsCollisionFree Z0 :=
        (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hcoll
      by_contra hle
      have hle' : ProofsB.rieszEnergy 2 N Z0 ≤ (N : ℝ) ^ 2 := le_of_not_gt hle
      obtain ⟨s, hsI, hsbad⟩ := hZ0
      exact hsbad (minSeparationAtLeast_flow_of_energy_le hN (hS N) hfree hle' s hsI.1)
  have hcoll0 : μ (collisionSet N) = 0 :=
    initialProductLaw_collisionSet_eq_zero_of_profile hbase N
  have hcoll0' : μ.real (collisionSet N) = 0 := by
    simp [Measure.real_def, hcoll0]
  have hEbad : μ.real {Z0 : Config N |
      (N : ℝ) ^ 2 < ProofsB.rieszEnergy 2 N Z0} ≤ C / (N : ℝ) := hE N hN
  have hsum : μ.real (collisionSet N) +
      μ.real {Z0 : Config N | (N : ℝ) ^ 2 < ProofsB.rieszEnergy 2 N Z0} ≤
        0 + C / (N : ℝ) := by
    simpa [hcoll0'] using hEbad
  calc μ.real bad
      ≤ μ.real (collisionSet N ∪
          {Z0 : Config N | (N : ℝ) ^ 2 < ProofsB.rieszEnergy 2 N Z0}) :=
        measureReal_mono (μ := μ) hsub
    _ ≤ μ.real (collisionSet N) +
          μ.real {Z0 : Config N | (N : ℝ) ^ 2 < ProofsB.rieszEnergy 2 N Z0} :=
        measureReal_union_le _ _
    _ ≤ 0 + C / (N : ℝ) := hsum
    _ = C / (N : ℝ) := zero_add _

end RieszChaos
