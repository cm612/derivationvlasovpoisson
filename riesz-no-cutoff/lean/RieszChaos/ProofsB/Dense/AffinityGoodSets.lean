module

public import RieszChaos.ProofsB.Dense.DenseClosure

/-! # Actual open neighbourhood conditions for the dense affinity argument -/

@[expose] public section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped Topology

/-- The good set tests a finite initial segment of the countable time
list and one clipped time integral, for each reference choice. -/
noncomputable def dense_affinity_good
    (A T : ℝ) (r : ℕ→ℝ) (τ : ℕ→ℝ)
    (a : CbSmoothProfile → ℕ → FixedQChoice → ℝ → ℝ) (j N : ℕ) :
    Set CbSmoothProfile :=
  (⋂ i : Fin (j+1), ⋂ choice : FixedQChoice,
    profileOA A ∩ {u | a u N choice (τ i) < Real.exp (-(2*j*r N))}) ∩
  (⋂ choice : FixedQChoice, profileOA A ∩ {u |
    (∫ t in Ioc (0:ℝ) T, min 1 (Real.exp (j*r N)*a u N choice t)) < ((1:ℝ)/2)^j})

/-- The needed continuity is only relative to the open profile ball. -/
theorem dense_affinity_good_open
    (A T : ℝ) (r : ℕ→ℝ) (τ : ℕ→ℝ)
    (a : CbSmoothProfile → ℕ → FixedQChoice → ℝ → ℝ) (j N : ℕ)
    (hpoint : ∀ i : Fin (j+1), ∀ choice : FixedQChoice,
      ContinuousOn (fun u=>a u N choice (τ i)) (profileOA A))
    (htime : ∀ choice : FixedQChoice, ContinuousOn (fun u=>
      ∫ t in Ioc (0:ℝ) T, min 1 (Real.exp (j*r N)*a u N choice t)) (profileOA A)) :
    IsOpen (dense_affinity_good A T r τ a j N) := by
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro choice
    exact (hpoint i choice).isOpen_inter_preimage (isOpen_profileOA A) isOpen_Iio
  · apply isOpen_iInter_of_finite
    intro choice
    exact (htime choice).isOpen_inter_preimage (isOpen_profileOA A) isOpen_Iio

theorem dense_affinity_good_subset
    (A T : ℝ) (r : ℕ→ℝ) (τ : ℕ→ℝ)
    (a : CbSmoothProfile → ℕ → FixedQChoice → ℝ → ℝ) (j N : ℕ) :
    dense_affinity_good A T r τ a j N ⊆ profileOA A := by
  intro u hu
  exact (mem_iInter.mp hu.2 .pure).1

/-- To prove density, it suffices to exhibit one nearby perturbation for
which each fixed accuracy is eventually attained. There is no need for
uniform convergence in the profile. -/
theorem dense_affinity_good_density
    (A T : ℝ) (r : ℕ→ℝ) (τ : ℕ→ℝ)
    (a : CbSmoothProfile → ℕ → FixedQChoice → ℝ → ℝ)
    (local_pick : ∀ u∈profileOA A, ∀ V : Set CbSmoothProfile,
      IsOpen V → u∈V → ∃ v∈V, ∃ s : ℕ→ℕ, StrictMono s ∧
        ∀ j, ∀ᶠ q in atTop, v ∈ dense_affinity_good A T r τ a j (s q)) :
    ∀ j, IsDenseSubset (⋃ N > j, dense_affinity_good A T r τ a j N) (profileOA A) := by
  intro j
  refine ⟨?_ ,?_⟩
  · intro u hu
    obtain ⟨N,hN⟩ := mem_iUnion.mp hu
    obtain ⟨_,hg⟩ := mem_iUnion.mp hN
    exact dense_affinity_good_subset A T r τ a j N hg
  · intro u hu
    apply mem_closure_iff.2
    intro V hV huV
    obtain ⟨v,hv,s,hs,hg⟩ := local_pick u hu V hV huV
    obtain ⟨q,hq,hq'⟩ := ((hs.tendsto_atTop.eventually_ge_atTop (j+1)).and (hg j)).exists
    exact ⟨v,hv,mem_iUnion.mpr ⟨s q,mem_iUnion.mpr ⟨by omega,hq'⟩⟩⟩

end RieszChaos
