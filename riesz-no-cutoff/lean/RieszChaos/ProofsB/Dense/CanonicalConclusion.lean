module

public import RieszChaos.ProofsB.Dense.CanonicalDatum
public import RieszChaos.ProofsB.Dense.ClippedContinuity

/-! # The exact frozen conclusion needs analytic estimates only on canonical flows -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set
open scoped Topology

theorem dense_canonical_conclusions_transfer {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile→FixedDatumRaw}
    (hdata : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T (X u))
    (hCat : CorDenseDenseGdelta T k r D (denseCanonicalDatum ∘ X) A)
    (hRandom : CorDenseRandomPerturbation T k r D (denseCanonicalDatum ∘ X) A) :
    CorDenseDenseGdelta T k r D X A ∧ CorDenseRandomPerturbation T k r D X A := by
  constructor
  · obtain ⟨G,hG,hDense,hs⟩ := hCat
    refine ⟨G,hG,hDense,?_⟩
    intro u hu
    have h : cbNorm16 u < A := hDense.1 hu
    have h' : u∈profileOA (A+1) := h.trans (by linarith)
    exact dense_canonical_subsequence_transfer (hdata u h') (hs u hu)
  · intro u hu V₀ hO h0
    obtain ⟨V,hVO,hV0,hSub,hIn,ν,hν,hνV,hs⟩ := hRandom u hu V₀ hO h0
    refine ⟨V,hVO,hV0,hSub,hIn,ν,hν,hνV,?_⟩
    filter_upwards [hνV,hs] with v hv H
    exact dense_canonical_subsequence_transfer (hdata (u+v) (hIn v hv)) H

/-- No arbitrary totalisation, threshold-event regularity or integrated
time-continuity input is needed. What remains is the local measurable
marginal affinity estimate and pointwise continuity of the actual
affinities on the canonical family. -/
theorem dense_conclusions_from_canonical_affinities {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile→FixedDatumRaw}
    (τ : ℕ→ℝ) (hτ : range τ = D) (hD : D⊆Ioc (0:ℝ) T) (hcD : D.Countable)
    (hk : ∀ N, k N ≤ N) (hr : ∀ᶠ N in atTop, 1 ≤ r N)
    (hdata : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T (X u))
    (hpoint : ∀ N c t, ContinuousOn
      (fun u=>denseProfileAffinity k (denseCanonicalDatum ∘ X) u N c t) (profileOA A))
    (hmeas : ∀ u∈profileOA A, ∀ N c,
      Measurable (denseProfileAffinity k (denseCanonicalDatum ∘ X) u N c))
    (hlocal : DenseLocalAffinityInput A T k r D (denseCanonicalDatum ∘ X)) :
    CorDenseDenseGdelta T k r D X A ∧ CorDenseRandomPerturbation T k r D X A := by
  have hdata' : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T ((denseCanonicalDatum ∘ X) u) :=
    fun u hu => dense_canonical_datum_smooth (hdata u hu)
  have hdec := dense_scaled_decay_from_affinity_averages hcD hlocal
  refine dense_canonical_conclusions_transfer hdata ?_ ?_
  · apply dense_category_from_affinity_decay τ hτ hD hk hr hdata' hpoint ?_ hmeas hdec
    intro j N c
    exact dense_clipped_time_continuity A T _ (Real.exp_nonneg _)
      (fun u t=>denseProfileAffinity k (denseCanonicalDatum ∘ X) u N c t)
      (fun u _=>dense_profile_affinity_nonneg _ _ u N c) (fun u hu=>hmeas u hu N c)
      (fun t _=>hpoint N c t)
  · exact dense_random_from_affinity_decay hD hk (hr.mono fun _ hh=>lt_of_lt_of_le zero_lt_one hh)
      (fun u hu=>dense_canonical_datum_smooth (hdata u hu))
      (dense_scaled_decay_from_affinity_averages hcD hlocal)

end RieszChaos.ProofsB
