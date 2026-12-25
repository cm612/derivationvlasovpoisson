module

public import RieszChaos.ProofsB.Dense.CategoryFromAffinity

/-! # Exact frozen conclusion with only affinity-side inputs -/

@[expose] public section
namespace RieszChaos
open Filter MeasureTheory Set
open scoped Topology

def DenseAffinityAnalyticInput (A T : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (r : ℕ → ℝ),
    (∀ N : ℕ, k N ≤ N) →
    Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
    (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
    Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
    ∀ (D : Set ℝ), IsDenseSubset D (Ioc (0:ℝ) T) → D.Countable →
      ∀ (X : CbSmoothProfile → FixedDatumRaw),
        (∀ u ∈ profileOA (A+1), fixedDatumInitial (X u) = normalizedExpDensity u) →
        (∀ u ∈ profileOA (A+1), IsSmoothFixedDatum T (X u)) →
          (∀ N choice t, ContinuousOn (fun u=>denseProfileAffinity k X u N choice t) (profileOA A)) ∧
          (∀ j N choice, ContinuousOn (fun u=>
            ∫ t in Ioc (0:ℝ) T, min 1 (Real.exp (j*r N)*denseProfileAffinity k X u N choice t))
            (profileOA A)) ∧
          (∀ u ∈ profileOA A, ∀ N choice, Measurable (denseProfileAffinity k X u N choice)) ∧
          DenseLocalAffinityInput A T k r D X

/-- Reduces cor:dense to continuity and fixed-time summability of the
actual marginal affinities. No measurable or continuous likelihood-event
family is assumed. -/
theorem dense_corollary_of_affinity_inputs
    (inputs : ∀ A : ℝ, 0<A → ∃ T : ℝ, 0<T ∧ DenseAffinityAnalyticInput A T) :
    ∀ A : ℝ, 0 < A →
      ∃ T_A : ℝ, 0 < T_A ∧
        ∀ (k : ℕ → ℕ) (r : ℕ → ℝ),
          (∀ N : ℕ, k N ≤ N) →
          Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
          (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
          Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
          ∀ (D : Set ℝ),
            IsDenseSubset D (Set.Ioc (0 : ℝ) T_A) →
            D.Countable →
            ∀ (X : CbSmoothProfile → FixedDatumRaw),
              (∀ u ∈ profileOA (A + 1),
                fixedDatumInitial (X u) = normalizedExpDensity u) →
              (∀ u ∈ profileOA (A + 1), IsSmoothFixedDatum T_A (X u)) →
                CorDenseDenseGdelta T_A k r D X A ∧
                CorDenseRandomPerturbation T_A k r D X A := by
  intro A hA
  obtain ⟨T,hT,H⟩ := inputs A hA
  refine ⟨T,hT,?_⟩
  intro k r hk hkn hr hRN D hD hcD X hX hdata
  obtain ⟨hp,ht,hm,hL⟩ := H k r hk hkn hr hRN D hD hcD X hX hdata
  have hne : D.Nonempty := by
    by_contra hEmpty
    have hmem : T ∈ closure D := hD.2 ⟨hT,le_rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hEmpty,closure_empty] at hmem
    exact hmem
  obtain ⟨τ,hτ⟩ := hcD.exists_eq_range hne
  have hdec := dense_scaled_decay_from_affinity_averages hcD hL
  exact ⟨dense_category_from_affinity_decay τ hτ.symm hD.1 hk hr hdata hp ht hm hdec,
    dense_random_from_affinity_decay hD.1 hk (hr.mono fun _ h => lt_of_lt_of_le zero_lt_one h)
      hdata hdec⟩

end RieszChaos
