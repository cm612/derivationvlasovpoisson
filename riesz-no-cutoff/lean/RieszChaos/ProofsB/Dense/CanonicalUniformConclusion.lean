module

public import RieszChaos.ProofsB.Dense.CanonicalConclusion
public import RieszChaos.ProofsB.Dense.UniformProfileContinuity
public import RieszChaos.ProofsB.Dense.ObservedTimeMeasurable

/-! # Dense category and random conclusions with dynamical a priori bounds -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

private theorem dense_zero_prob_unique (F G : Measure (Config 0))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] : F = G := by
  ext s hs
  by_cases hp : (0 : Config 0) ∈ s
  · have he : s = univ := eq_univ_of_forall fun z =>
      (show z = 0 from Subsingleton.elim _ _).symm ▸ hp
    simp [he]
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      hp ((show z = 0 from Subsingleton.elim _ _) ▸ hz)
    simp [he]

private theorem dense_canonical_affinity_zero_cont {A T t : ℝ} (ht : t∈fixedTimeInterval T)
    (k : ℕ→ℕ) (hk : k 0 ≤ 0) (X : CbSmoothProfile→FixedDatumRaw)
    (hData : ∀ u∈profileOA A, IsSmoothFixedDatum T (X u)) (c : FixedQChoice) :
    ContinuousOn (fun u=>denseProfileAffinity k (denseCanonicalDatum ∘ X) u 0 c t)
      (profileOA A) := by
  have hk0 : k 0 = 0 := Nat.eq_zero_of_le_zero hk
  let Q : Measure (Config 0) := Measure.dirac 0
  haveI : IsProbabilityMeasure Q := inferInstance
  have HH : ContinuousOn (fun _ : CbSmoothProfile => rnAffinityReal (volume : Measure (Config 0)) Q Q) (profileOA A) := continuousOn_const
  apply HH.congr
  intro u hu
  let x := denseCanonicalDatum (X u)
  have hx := dense_canonical_datum_smooth (hData u hu)
  haveI : IsProbabilityMeasure (particleLaw (fixedDatumFlows x 0) (fixedDatumProfile x 0) t) :=
    hx.particleLaw_isProbability_profile 0 t
  haveI : IsProbabilityMeasure
      (marginalLaw (fixedDatumFlows x 0) (fixedDatumProfile x 0) t 0 le_rfl) :=
    isProbabilityMeasure_marginalLaw le_rfl _ _ _
  haveI : IsProbabilityMeasure (fixedReferenceMarginalLaw c (fixedDatumProfile x) 0 0 t) :=
    hx.referenceMarginalLaw_isProbability c 0 0 ht
  unfold denseProfileAffinity
  rw [hk0]
  unfold denseActualMarginalAffinity
  dsimp only [Function.comp_apply]
  rw [dite_eq_left (le_rfl : (0:ℕ) ≤ 0)]
  change rnAffinityReal volume (marginalLaw (fixedDatumFlows x 0) (fixedDatumProfile x 0) t 0 le_rfl)
    (fixedReferenceMarginalLaw c (fixedDatumProfile x) 0 0 t) = _
  rw [dense_zero_prob_unique (marginalLaw (fixedDatumFlows x 0) (fixedDatumProfile x 0) t 0 le_rfl) Q,
    dense_zero_prob_unique (fixedReferenceMarginalLaw c (fixedDatumProfile x) 0 0 t) Q]

/-- Once the smooth family carries uniform short-time bounds and the
local parameter blocks give the measured affinity estimate, the
category and random conclusions follow for the original datum family.
No continuity of the profile outside the observation interval is
needed. Counts below 2 may be discarded from the Baire tests. -/
theorem dense_canonical_uniform_conclusions
    {A T : ℝ} {D : Set ℝ} {X : CbSmoothProfile → FixedDatumRaw}
    (hA : 0 ≤ A) (k : ℕ → ℕ) (r : ℕ → ℝ) (hk : ∀ N, k N ≤ N)
    (hr : ∀ᶠ N in atTop, 1 ≤ r N)
    (τ : ℕ → ℝ) (hτ : range τ = D) (hD : D⊆Ioc (0:ℝ) T) (hcD : D.Countable)
    (hdata : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T (X u))
    (hinit : ∀ u∈profileOA A, fixedDatumInitial (X u) = normalizedExpDensity u)
    (B : DenseCommonFrameBounds A T X)
    (hmeas : ∀ u∈profileOA A, ∀ N c,
      Measurable (denseProfileAffinity k (denseCanonicalDatum ∘ X) u N c))
    (hlocal : DenseLocalAffinityInput A T k r D (denseCanonicalDatum ∘ X)) :
    CorDenseDenseGdelta T k r D X A ∧ CorDenseRandomPerturbation T k r D X A := by
  let Y := denseCanonicalDatum ∘ X
  have hd (u : CbSmoothProfile) (hu : u∈profileOA A) : IsSmoothFixedDatum T (X u) :=
    hdata u ((show cbNorm16 u < A from hu).trans (by linarith))
  have hdata' : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T (Y u) :=
    fun u hu=>dense_canonical_datum_smooth (hdata u hu)
  have hpoint (N : ℕ) (c : FixedQChoice) (t : ℝ) (ht : t∈Ioc (0:ℝ) T) :
      ContinuousOn (fun u=>denseProfileAffinity k Y u N c t) (profileOA A) := by
    by_cases hN : 1 ≤ N
    · exact dense_canonical_affinity_continuity_of_uniform_frame hA hN ⟨ht.1.le,ht.2⟩
        k (hk N) X hd hinit B c
    · have hN' : N=0 := by omega
      subst N
      exact dense_canonical_affinity_zero_cont ⟨ht.1.le,ht.2⟩ k (hk 0) X hd c
  have hdec := dense_scaled_decay_from_affinity_averages hcD hlocal
  refine dense_canonical_conclusions_transfer hdata ?_ ?_
  · apply dense_category_from_affinity_decay_on_times τ hτ hD hk hr hdata'
      (fun N c i=>hpoint N c (τ i) (hD (hτ ▸ mem_range_self i))) ?_ hmeas hdec
    intro j N c
    exact dense_clipped_time_continuity A T _ (Real.exp_nonneg _)
      (fun u t=>denseProfileAffinity k Y u N c t) (fun u _=>dense_profile_affinity_nonneg k Y u N c)
      (fun u hu=>hmeas u hu N c) (hpoint N c)
  · exact dense_random_from_affinity_decay hD hk (hr.mono fun _ h=>lt_of_lt_of_le zero_lt_one h)
      hdata' hdec

/-- On the observation window the exact time measurability is automatic. -/
theorem dense_canonical_uniform_conclusions_from_scaled
    {A T : ℝ} {D : Set ℝ} {X : CbSmoothProfile → FixedDatumRaw}
    (hA : 0 ≤ A) (k : ℕ → ℕ) (r : ℕ → ℝ) (hk : ∀ N, k N ≤ N)
    (hr : ∀ᶠ N in atTop, 1 ≤ r N)
    (τ : ℕ → ℝ) (hτ : range τ = D) (hD : D⊆Ioc (0:ℝ) T) (hcD : D.Countable)
    (hdata : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T (X u))
    (hinit : ∀ u∈profileOA A, fixedDatumInitial (X u) = normalizedExpDensity u)
    (B : DenseCommonFrameBounds A T X)
    (hdec : DenseLocalScaledDecay A T k r D (denseCanonicalDatum ∘ X)) :
    CorDenseDenseGdelta T k r D X A ∧ CorDenseRandomPerturbation T k r D X A := by
  let Y := denseCanonicalDatum ∘ X
  have hd (u : CbSmoothProfile) (hu : u∈profileOA A) : IsSmoothFixedDatum T (X u) :=
    hdata u ((show cbNorm16 u < A from hu).trans (by linarith))
  have hdata' : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T (Y u) :=
    fun u hu=>dense_canonical_datum_smooth (hdata u hu)
  have hpoint (N : ℕ) (c : FixedQChoice) (t : ℝ) (ht : t∈Ioc (0:ℝ) T) :
      ContinuousOn (fun u=>denseProfileAffinity k Y u N c t) (profileOA A) := by
    by_cases hN : 1 ≤ N
    · exact dense_canonical_affinity_continuity_of_uniform_frame hA hN ⟨ht.1.le,ht.2⟩
        k (hk N) X hd hinit B c
    · have hN' : N=0 := by omega
      subst N
      exact dense_canonical_affinity_zero_cont ⟨ht.1.le,ht.2⟩ k (hk 0) X hd c
  have hmeas (u : CbSmoothProfile) (hu : u∈profileOA A) (N : ℕ) (c : FixedQChoice) :
      AEMeasurable (denseProfileAffinity k Y u N c) (volume.restrict (Ioc (0:ℝ) T)) := by
    have hx := dense_canonical_datum_smooth (hd u hu)
    have hm := dense_observed_affinity_measurableOn hx N (k N) c
    have hM : AEMeasurable (denseProfileAffinity k Y u N c) (volume.restrict (fixedTimeInterval T)) :=
      aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hm
    exact hM.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine dense_canonical_conclusions_transfer hdata ?_ ?_
  · apply dense_category_from_affinity_decay_on_times_ae τ hτ hD hk hr hdata'
      (fun N c i=>hpoint N c (τ i) (hD (hτ ▸ mem_range_self i))) ?_ hmeas hdec
    intro j N c
    exact dense_clipped_time_continuity_ae A T _ (Real.exp_nonneg _)
      (fun u t=>denseProfileAffinity k Y u N c t) (fun u _=>dense_profile_affinity_nonneg k Y u N c)
      (fun u hu=>hmeas u hu N c) (hpoint N c)
  · exact dense_random_from_affinity_decay hD hk (hr.mono fun _ h=>lt_of_lt_of_le zero_lt_one h)
      hdata' hdec

theorem dense_canonical_uniform_conclusions_on_window
    {A T : ℝ} {D : Set ℝ} {X : CbSmoothProfile → FixedDatumRaw}
    (hA : 0 ≤ A) (k : ℕ → ℕ) (r : ℕ → ℝ) (hk : ∀ N, k N ≤ N)
    (hr : ∀ᶠ N in atTop, 1 ≤ r N)
    (τ : ℕ → ℝ) (hτ : range τ = D) (hD : D⊆Ioc (0:ℝ) T) (hcD : D.Countable)
    (hdata : ∀ u∈profileOA (A+1), IsSmoothFixedDatum T (X u))
    (hinit : ∀ u∈profileOA A, fixedDatumInitial (X u) = normalizedExpDensity u)
    (B : DenseCommonFrameBounds A T X)
    (hlocal : DenseLocalAffinityInput A T k r D (denseCanonicalDatum ∘ X)) :
    CorDenseDenseGdelta T k r D X A ∧ CorDenseRandomPerturbation T k r D X A :=
  dense_canonical_uniform_conclusions_from_scaled hA k r hk hr τ hτ hD hcD hdata hinit B
    (dense_scaled_decay_from_affinity_averages hcD hlocal)

end RieszChaos.ProofsB
