module

public import RieszChaos.Main.Covariance

/-!
# Marginal Gaussian approximation and contiguity (`theo:main`)

This module states Theorem 1 (`theo:main`, `eq:TV`) of
`Coulomb-subcritical-rev1.tex`, TeX 140–156.  The covariance and Gaussian
coordinate laws are defined in `Main/Covariance`; the particle and product
laws are those of `Setting/Measures`.

The uniform TV statement uses the literal supremum over
`0 ≤ t ≤ T` and `1 ≤ k ≤ N`.  The dichotomy at a fixed time in `(0,T]`
uses `(k_N : ℝ) = o(N)` in Mathlib's `Asymptotics.IsLittleO` sense.  Mutual
contiguity is stated for arbitrary sequences of times in `[0,T]` and
measurable events, with probabilities converted to real numbers by
`Measure.real`.

Arbitrary linearised data and centred bases are universally quantified;
existence is supplied separately by `exists_linearisedData` and the centred-
basis node. No Hilbert–Schmidt, strict-loss, Gaussian-approximation or
contiguity assertion of the paper is an additional hypothesis. The four
component theorems are
Phase-2 `sorry` nodes, and `theorem_main` packages exactly their conclusions.
-/

@[expose] public section

open Filter Asymptotics MeasureTheory ProbabilityTheory
open scoped Topology

namespace RieszChaos

/-! ## The uniform error in `eq:TV` -/

/-- The error in `eq:TV` at a time in `[0,T]` (TeX 146–151). -/
noncomputable def mainProcessTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    {t : ℝ} (ht : t ∈ processTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact mainTVError D B S t
    (mem_profileTimeInterval_of_mem_processTimeInterval ht) k hk

/-- The literal supremum in `eq:TV`, over `t ∈ [0,T]` and `1 ≤ k ≤ N`
(TeX 146–151).  At `N = 0` the indexing type is empty and `sSup ∅ = 0` in
`ℝ`, which is consistent with the limit as `N → ∞`. -/
noncomputable def mainTVSupremum {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact sSup (Set.range (fun q : (processTimeInterval T) ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} =>
    mainProcessTVError D B (S N) q.1.2 q.2.1 q.2.2.2))

/-- The `N = 0` supremum is empty and hence vanishes under the real `sSup`
convention. -/
theorem mainTVSupremum_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    mainTVSupremum D B S 0 = 0 := by
  let _ := D.finiteMeasure
  let _ : IsEmpty {k : ℕ // 1 ≤ k ∧ k ≤ 0} :=
    ⟨fun k => by
      have h : 1 ≤ 0 := k.2.1.trans k.2.2
      omega⟩
  unfold mainTVSupremum
  rw [Set.range_eq_empty, Real.sSup_empty]

/-- Every `eq:TV` error is at most one, since both distances lie in `[0,1]`. -/
theorem mainTVError_le_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0))
    (D : LinearisedData α T f) (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    mainTVError D B S t ht k hk ≤ 1 := by
  let _ := hprob
  letI : IsProbabilityMeasure (vlasovMeasure f t) :=
    D.frame.isProbabilityMeasure_vlasovMeasure hprob ht
  letI : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    isProbabilityMeasure_initialProductLaw hprob
  letI : IsProbabilityMeasure (particleLaw S (f 0) t) :=
    isProbabilityMeasure_particleLaw (isProbabilityMeasure_initialProductLaw hprob) S t
  letI : IsProbabilityMeasure (marginalLaw S (f 0) t k hk) :=
    isProbabilityMeasure_firstKMarginal k hk
  letI : IsProbabilityMeasure (productLaw f t k) :=
    isProbabilityMeasure_productLaw (D.frame.isProbabilityMeasure_vlasovMeasure hprob ht)
  letI : IsProbabilityMeasure (gaussianLaw B (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht)) :=
    (gaussianLaw_spec B (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht)).1
  letI : IsProbabilityMeasure (gaussianIdentityLaw B) :=
    (gaussianLaw_spec B (ContinuousLinearMap.id ℝ (centredL2 (vlasovMeasure f 0)))
      isCovarianceOperator_id).1
  have h₁ : tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) ≤ 1 :=
    tvDistPaper_le_one _ _
  have h₂ : covarianceDistance B (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht) ≤ 1 :=
    tvDistPaper_le_one _ _
  have h₁0 : 0 ≤ tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) :=
    tvDistPaper_nonneg _ _
  have h₂0 : 0 ≤ covarianceDistance B (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht) :=
    tvDistPaper_nonneg _ _
  unfold mainTVError
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The range used by `mainTVSupremum` is bounded above by one. -/
theorem mainTVSupremum_bddAbove {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0))
    (D : LinearisedData α T f) (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    BddAbove (Set.range (fun q : (processTimeInterval T) ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} => mainProcessTVError D B (S N) q.1.2 q.2.1 q.2.2.2)) := by
  refine ⟨1, ?_⟩
  rintro y ⟨q, rfl⟩
  exact mainTVError_le_one hprob D B (S N) q.1.1 (mem_profileTimeInterval_of_mem_processTimeInterval q.1.2) q.2.1 q.2.2.2

/-! ## Hilbert–Schmidt covariance defect -/

/-- The first assertion of `theo:main`: `Sigma_t - I` is Hilbert–Schmidt
on the centred space (TeX 143–146). -/
theorem theorem_main_hilbertSchmidt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  exact sigma_sub_one_hilbertSchmidt hα1 hαmax hbase hstrong D t ht

/-! ## Uniform Gaussian approximation -/

/-- The uniform formula `eq:TV` of `theo:main` (TeX 146–151). -/
theorem theorem_main_tv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    Tendsto (mainTVSupremum D B S) atTop (𝓝 0) := by
  sorry

/-! ## The `k = o(N)` dichotomy -/

/-- At each fixed `t ∈ (0,T]`, the marginal TV distance tends to zero
exactly when `k_N = o(N)` (TeX 152–154). -/
theorem theorem_main_dichotomy {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N) :
    Tendsto (fun N : ℕ => tvDistPaper
      (marginalLaw (S N) (f 0) t (k N) (hk N)) (productLaw f t (k N)))
      atTop (𝓝 0) ↔
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  sorry

/-! ## Mutual contiguity of the full laws -/

/-- Mutual contiguity of the particle and product laws along every sequence
of times `t_N ∈ [0,T]` (TeX 154–156).  Events are measurable subsets;
`Measure.real` expresses their probabilities as real numbers. -/
theorem theorem_main_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    (t : ℕ → ℝ) (ht : ∀ N, t N ∈ processTimeInterval T)
    (A : (N : ℕ) → Set (Config N)) (hA : ∀ N, MeasurableSet (A N)) :
    Tendsto (fun N : ℕ =>
      (particleLaw (S N) (f 0) (t N)).real (A N)) atTop (𝓝 0) ↔
    Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0) := by
  sorry

/-! ## Packaged headline theorem -/

/-- Theorem 1 (`theo:main`) of `Coulomb-subcritical-rev1.tex`, TeX 140–156.

Under `eq:base`, `1 < α ≤ 1927/1000`, and `eq:strong` when
`9 - √51 ≤ α`, for every family of Riesz particle flows:

* `Sigma_t - I` is Hilbert–Schmidt for every `t ∈ [0,T+1]`;
* the supremum over `t ∈ [0,T]` and `1 ≤ k ≤ N` of the absolute difference
  between the marginal and Gaussian TV distances tends to zero;
* at every fixed `t ∈ (0,T]`, marginal TV convergence to zero is equivalent
  to `k_N = o(N)`; and
* for every `t_N ∈ [0,T]` and every sequence of measurable events `A_N`,
  `F_{t_N}(A_N) → 0` iff `G_{t_N}(A_N) → 0`.

The quantifiers over the profile, flow family, fixed time, sequence `k`, time
sequence and events are exactly those of the component theorems above. -/
theorem theorem_main {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    (∀ t : ℝ, ∀ ht : t ∈ profileTimeInterval T,
      IsHilbertSchmidt (centredSigmaOperator D t ht - 1)) ∧
    Tendsto (mainTVSupremum D B S) atTop (𝓝 0) ∧
    (∀ {t : ℝ}, t ∈ Set.Ioc 0 T → ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
      Tendsto (fun N : ℕ => tvDistPaper
        (marginalLaw (S N) (f 0) t (k N) (hk N)) (productLaw f t (k N)))
        atTop (𝓝 0) ↔
      (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ))) ∧
    (∀ (t : ℕ → ℝ), (∀ N, t N ∈ processTimeInterval T) →
      ∀ (A : (N : ℕ) → Set (Config N)), (∀ N, MeasurableSet (A N)) →
        (Tendsto (fun N : ℕ =>
          (particleLaw (S N) (f 0) (t N)).real (A N)) atTop (𝓝 0) ↔
        Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0))) := by
  refine ⟨?_, theorem_main_tv hα1 hαmax hbase hstrong S hS D B,
    ?_, ?_⟩
  · intro t ht
    exact theorem_main_hilbertSchmidt hα1 hαmax hbase hstrong D t ht
  · intro t ht k hk
    exact theorem_main_dichotomy hα1 hαmax hbase hstrong S hS ht k hk
  · intro t ht A hA
    exact theorem_main_contiguity hα1 hαmax hbase hstrong S hS t ht A hA

end RieszChaos
