module

public import RieszChaos.ProofsB.VarSup.UniformTV
public import RieszChaos.ProofsB.VarSup.CylinderProcess

public import RieszChaos.ProofsB.VarSup.LikelihoodContiguity

public import RieszChaos.ProofsB.VarSup.ShiftFixed
public import RieszChaos.ProofsB.VarSup.BlockSuffices
public import RieszChaos.ProofsB.VarSup.BlockNecessary

public import RieszChaos.ProofsB.VarSup.ShiftNecessary
public import RieszChaos.ProofsB.VarSup.ShiftError

public import RieszChaos.ProofsB.VarSup.ShiftContiguity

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

private theorem joint_of_process {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (P : ProofsB.VarSupExperiment hbase) : P.Joint := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun n => isProbabilityMeasure_initialProductLaw_of_base hbase n
  intro d a
  let φ := fun i => ProofsB.varSupProcessTest hbase (a i)
  obtain ⟨L⟩ := exists_continuousLimitModel hα1 hαmax hbase hstrong P.D P.W P.res φ
  let ψ := fun i => Classical.choice
    (exists_adjointRepresentative hα1 hαmax hbase hstrong P.D (φ i))
  refine ⟨fun n z => processJointPath hbase P.D (P.S n) (P.hS n) φ z,
    processLimitPath P.D P.W P.res φ L,
    (theorem_process hα1 hαmax hbase hstrong P.S P.hS φ P.D P.W P.res L ψ).1,?_,?_⟩
  · intro n t
    have hz : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    have hfin := (hbase.schwartz.contDiff 0 hz).continuous.measurable
    have hfree : ∀ᵐ Z ∂initialProductLaw (f 0) n, IsCollisionFree Z := by
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
      intro Z hZ
      by_contra hn
      exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hn)
    filter_upwards [hfree] with z hZ
    rw [processJointPath_eq_of_collisionFree hbase P.D (P.S n) (P.hS n) φ hZ]
    exact ⟨ProofsB.varSup_cylinder_sample P a t z,rfl⟩
  · intro t
    filter_upwards [L.ae_eq t] with z hz
    unfold processLimitPath
    rw [hz]
    exact ⟨ProofsB.varSup_cylinder_field P a t z,rfl⟩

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
  let _ := D.finiteMeasure
  let W := chosenIsonormalData (Lp ℝ 2 (vlasovMeasure f 0))
  let res := fun t ht => Classical.choice
    (exists_A_t_spectralResolution hα1 hαmax hbase hstrong D (t := t) ht)
  let P : ProofsB.VarSupExperiment hbase := ⟨S, _hS, D, W, res⟩
  have h : P.Joint := joint_of_process hα1 hαmax hbase hstrong P
  let X (n : ℕ) := processTimeInterval T × {j : ℕ // 1 ≤ j ∧ j ≤ n}
  let t (n : ℕ) (q : X n) : processTimeInterval T := q.1
  let s (n : ℕ) (_ : X n) : processTimeInterval T := ⟨0,le_rfl,hbase.hT.le⟩
  let k (n : ℕ) (q : X n) : ℕ := q.2.1
  have hk (n : ℕ) (q : X n) : k n q ≤ n := q.2.2.2
  have ht (n : ℕ) (q : X n) := mem_profileTimeInterval_of_mem_processTimeInterval (t n q).2
  let A (n : ℕ) (q : X n) := centredSigmaOperator D (t n q) (ht n q)
  let ρ (n : ℕ) (q : X n) := gaussianLaw B (centredCovariance D (k n q) (hk n q)
    (t n q) (ht n q)) (isCovarianceOperator_scaledSigma D (k n q) (hk n q) _ (ht n q))
  have hc := ProofsB.varSup_uniform_tv P h s t k hk B A (fun _ _ _ => rfl)
    ρ (gaussianIdentityLaw B) (fun _ _ => gaussianLaw_spec B _ _)
    (gaussianLaw_spec B _ isCovarianceOperator_id)
  simp only [s,sub_zero] at hc
  exact hc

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
  have ha : IsRieszExponent α :=
    ⟨hα1,hαmax.trans_lt (by norm_num [maxSubcriticalAlpha])⟩
  obtain ⟨P⟩ := exists_linearisedPropagatorData ha hbase
  let D := LinearisedData.ofPropagatorData P
  let W := chosenIsonormalData (Lp ℝ 2 (vlasovMeasure f 0))
  let res := fun t ht => Classical.choice
    (exists_A_t_spectralResolution hα1 hαmax hbase hstrong D (t := t) ht)
  let φ : Fin 0 → ProcessTest f T := Fin.elim0
  obtain ⟨L⟩ := exists_continuousLimitModel hα1 hαmax hbase hstrong D W res φ
  let ψ : ∀ k, AdjointRepresentative D (φ k) := fun k => Fin.elim0 k
  have h := (theorem_process hα1 hαmax hbase hstrong S _hS φ D W res L ψ).1
  refine ProofsB.varSup_likelihood_contiguity hbase ha S _hS D W res
    (fun n z => processJointPath hbase D (S n) (_hS n) φ z)
    (processLimitPath D W res φ L) ?_ ?_ h t ht A hA
  · intro n z hz a
    rw [processJointPath_eq_of_collisionFree hbase D (S n) (_hS n) φ hz]
    rfl
  · intro a
    filter_upwards [L.ae_eq a] with z hz
    exact congrArg Prod.snd hz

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
  have ha : 1 < α ∧ α < 2 := ⟨hα1,hαmax.trans_lt (by norm_num [maxSubcriticalAlpha])⟩
  have htime : t ∈ processTimeInterval T := ⟨ht.1.le,ht.2⟩
  constructor
  · intro htv
    obtain ⟨P⟩ := exists_linearisedPropagatorData ⟨ha.1,ha.2.trans (by norm_num)⟩ hbase
    let D := LinearisedData.ofPropagatorData P
    let _ := D.finiteMeasure
    obtain ⟨B⟩ := exists_countableCentredBasis hbase
    let ht' := mem_profileTimeInterval_of_mem_processTimeInterval htime
    let ν (n : ℕ) := gaussianLaw B
      (centredCovariance D (k n) (hk n) t ht')
      (isCovarianceOperator_scaledSigma D (k n) (hk n) t ht')
    refine ProofsB.varSup_block_necessary hbase ha D B ht k hk ν (gaussianIdentityLaw B)
      (fun n => gaussianLaw_spec B _ _) (gaussianLaw_spec B _ isCovarianceOperator_id) ?_
    let E (n : ℕ) (q : processTimeInterval T × {j : ℕ // 1 ≤ j ∧ j ≤ n}) :=
      mainProcessTVError D B (S n) q.1.2 q.2.1 q.2.2.2
    refine ProofsB.varSup_shift_error_sup _ (fun n => tvDistPaper (ν n) (gaussianIdentityLaw B))
      E k htv (theorem_main_tv hα1 hαmax hbase hstrong S _hS D B)
      (mainTVSupremum_bddAbove (isProbabilityMeasure_vlasovMeasure_zero hbase) D B S) ?_
    intro n hn
    exact ⟨(⟨t,htime⟩,⟨k n,hn,hk n⟩),rfl⟩
  · exact ProofsB.varSup_block_suffices hbase ⟨ha.1,ha.2.trans (by norm_num)⟩ S _hS
      (fun _ => t) (fun _ => htime) k hk (fun A hA =>
        (theorem_main_contiguity hα1 hαmax hbase hstrong S _hS
          (fun _ => t) (fun _ => htime) A hA).mpr)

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


open scoped InnerProduct InnerProductSpace

/-- The flow `S_{t,s}` from time `s` to time `t`, written using the
autonomous one-parameter flow `S` as `S (t - s)` (TeX 158-166). -/
def timeShiftFlow {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) : Config N → Config N :=
  S (t - s)

lemma timeShiftFlow_apply {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) (Z : Config N) :
    timeShiftFlow S s t Z = S (t - s) Z := rfl

lemma timeShiftFlow_self {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) (s : ℝ) :
    timeShiftFlow S s s = id := by
  funext Z
  simp [timeShiftFlow, hS.zero]

lemma timeShiftFlow_comp {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {r s t : ℝ} {Z : Config N}
    (hZ : IsCollisionFree Z) :
    timeShiftFlow S s t (timeShiftFlow S r s Z) = timeShiftFlow S r t Z := by
  unfold timeShiftFlow
  have h := hS.flow_add (t - s) (s - r) Z hZ
  have hsum : (t - s) + (s - r) = t - r := by ring
  rw [hsum] at h
  exact h.symm

lemma timeShiftFlow_measurable {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) (s t : ℝ) :
    Measurable (timeShiftFlow S s t) :=
  hS.measurable (t - s)

lemma timeShiftFlow_volumePreserving {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) (s t : ℝ) :
    MeasurePreserving (timeShiftFlow S s t) volume volume :=
  hS.volume_preserving_global (t - s)

/-- The shifted particle law at time `t`, started at time `s` from
independent samples of `f_s`: `(S_{t,s})_# (f_s)^{⊗N}` (TeX 158-166). -/
noncomputable def timeShiftParticleLaw {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (s t : ℝ) : Measure (Config N) :=
  pushforwardLaw (timeShiftFlow S s t) (initialProductLaw (f s) N)

/-- The first-`k` marginal `(F_{t,s})^{(k)}` of the shifted particle law
(TeX 158-166). -/
noncomputable def timeShiftMarginalLaw {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (s t : ℝ) (k : ℕ) (hk : k ≤ N) : Measure (Config k) :=
  firstKMarginal (timeShiftParticleLaw S f s t) k hk

lemma timeShiftParticleLaw_self {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) (f : ℝ → Phase → ℝ) (s : ℝ) :
    timeShiftParticleLaw S f s s = initialProductLaw (f s) N := by
  unfold timeShiftParticleLaw pushforwardLaw
  rw [timeShiftFlow_self hS s, Measure.map_id]

lemma timeShiftParticleLaw_zero {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (t : ℝ) :
    timeShiftParticleLaw S f 0 t = particleLaw S (f 0) t := by
  unfold timeShiftParticleLaw particleLaw pushforwardLaw timeShiftFlow
  simp

lemma timeShiftMarginalLaw_zero {N : ℕ} (S : ℝ → Config N → Config N)
    (f : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) (hk : k ≤ N) :
    timeShiftMarginalLaw S f 0 t k hk = marginalLaw S (f 0) t k hk := by
  unfold timeShiftMarginalLaw marginalLaw
  rw [timeShiftParticleLaw_zero]

/-! ## Shifted centred covariance and Gaussian well-definedness -/

universe u

/-- The two-time covariance `Σ_{t,s} := U_{t,s} U_{t,s}^*` (TeX 143 and
158–166, with `U_{t,s}` in place of `U_t`). -/
noncomputable def Sigma_ts {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : ℝ → ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E :=
  (U t s) ∘L (U t s)†

lemma fixesConstants_of_inverse {μ : Measure Phase} [IsFiniteMeasure μ]
    {U V : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hUV : U ∘L V = 1) (hVU : V ∘L U = 1)
    (hU : FixesConstants U) : FixesConstants V := by
  intro c
  have hinj : Function.Injective U := by
    intro x y hxy
    have hVU_x : V (U x) = x := by
      have := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => T x) hVU
      simpa using this
    have hVU_y : V (U y) = y := by
      have := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => T y) hVU
      simpa using this
    rw [← hVU_x, ← hVU_y, hxy]
  have h1 : U (V (Lp.const 2 μ c)) = Lp.const 2 μ c := by
    have := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => T (Lp.const 2 μ c)) hUV
    simpa using this
  have h2 : U (Lp.const 2 μ c) = Lp.const 2 μ c := hU c
  exact hinj (h1.trans h2.symm)

lemma preservesAverage_of_inverse {μ : Measure Phase} [IsFiniteMeasure μ]
    {U V : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hUV : U ∘L V = 1) (hU : PreservesAverage U) : PreservesAverage V := by
  intro y
  have h : U (V y) = y := by
    have := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => T y) hUV
    simpa using this
  calc integralCLM₂ μ (V y)
      = integralCLM₂ μ (U (V y)) := (hU (V y)).symm
    _ = integralCLM₂ μ y := by rw [h]

lemma fixesConstants_timeShift {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    FixesConstants (D.Ufam t s) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hcomp : D.Ufam t 0 ∘L D.Ufam 0 s = D.Ufam t s :=
    D.propagator.composition t ht 0 h0 s hs
  have hinv := D.propagator.inverse hs h0
  have h0s : FixesConstants (D.Ufam 0 s) :=
    fixesConstants_of_inverse hinv.2 hinv.1 (D.fixesConstants s hs)
  intro c
  rw [← hcomp]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h0s c, D.fixesConstants t ht c]

lemma preservesAverage_timeShift {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    PreservesAverage (D.Ufam t s) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, hs.1.trans hs.2⟩
  have hcomp : D.Ufam t 0 ∘L D.Ufam 0 s = D.Ufam t s :=
    D.propagator.composition t ht 0 h0 s hs
  have hinv := D.propagator.inverse hs h0
  have h0s : PreservesAverage (D.Ufam 0 s) :=
    preservesAverage_of_inverse hinv.2 (D.preserves_average s hs)
  intro x
  rw [← hcomp]
  simp only [ContinuousLinearMap.comp_apply]
  rw [D.preserves_average t ht (D.Ufam 0 s x), h0s x]

lemma adjoint_fixesConstants_timeShift {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    FixesConstants ((D.Ufam t s)†) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact fixesConstants_adjoint_of_preservesAverage (preservesAverage_timeShift D hs ht)

lemma adjoint_preservesAverage_timeShift {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    PreservesAverage ((D.Ufam t s)†) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact adjoint_preservesAverage_of_fixesConstants (fixesConstants_timeShift D hs ht)

lemma average_sigmaShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    integralCLM₂ (vlasovMeasure f 0) (Sigma_ts D.Ufam t s x) =
      integralCLM₂ (vlasovMeasure f 0) x := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  unfold Sigma_ts
  simp only [ContinuousLinearMap.comp_apply]
  exact (preservesAverage_timeShift D hs ht (((D.Ufam t s)†) x)).trans
    (adjoint_preservesAverage_timeShift D hs ht x)

/-- `Σ_{t,s} := U_{t,s} U_{t,s}^*` restricted to the zero-average Hilbert
space `L²₀(f_0)` (TeX 143 and 158–166). -/
noncomputable def centredSigmaShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (s t : ℝ)
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact centredRestriction (Sigma_ts D.Ufam t s) (average_sigmaShifted D hs ht)

/-- The shifted covariance `I + (k/N)(Σ_{t,s} - I)` on `L²₀(f_0)`
(TeX 146–151 and 158–166). -/
noncomputable def centredCovarianceShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (_hk : k ≤ N)
    (s t : ℝ) (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0) := by
  letI := D.finiteMeasure
  exact (1 : centredL2 (vlasovMeasure f 0) →L[ℝ] centredL2 (vlasovMeasure f 0)) +
    ((k : ℝ) / (N : ℝ)) • (centredSigmaShifted D s t hs ht - 1)

/-- Positivity of `I + (k/N)(Σ_{t,s} - I)` for `k ≤ N` (TeX 146–151 and
158–166), including `N = 0`, with no Hilbert–Schmidt assumption. -/
theorem isCovarianceOperator_scaledSigmaShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    IsCovarianceOperator (centredCovarianceShifted D k hk s t hs ht) := by
  letI := D.finiteMeasure
  let c : ℝ := (k : ℝ) / (N : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    by_cases hN : N = 0
    · simp [c, hN]
    · have hNpos : (0 : ℝ) < (N : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      exact (div_le_one hNpos).2 (by exact_mod_cast hk)
  have hUS : IsSelfAdjoint (Sigma_ts D.Ufam t s) := by
    rw [isSelfAdjoint_iff_adjoint_eq]
    simp [Sigma_ts]
  have hCS : IsSelfAdjoint (centredSigmaShifted D s t hs ht) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hUS ⊢
    intro x y
    exact hUS (x : Lp ℝ 2 (vlasovMeasure f 0)) (y : Lp ℝ 2 (vlasovMeasure f 0))
  have hsigma (x : centredL2 (vlasovMeasure f 0)) :
      ⟪centredSigmaShifted D s t hs ht x, x⟫_ℝ =
        ‖((D.Ufam t s)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := by
    change ⟪(D.Ufam t s) (((D.Ufam t s)†) (x : Lp ℝ 2 (vlasovMeasure f 0))),
      (x : Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  constructor
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hCS ⊢
    intro x y
    have h := hCS x y
    change ⟪centredSigmaShifted D s t hs ht x, y⟫_ℝ =
      ⟪x, centredSigmaShifted D s t hs ht y⟫_ℝ at h
    change ⟪x + ((k : ℝ) / (N : ℝ)) • (centredSigmaShifted D s t hs ht x - x), y⟫_ℝ =
      ⟪x, y + ((k : ℝ) / (N : ℝ)) • (centredSigmaShifted D s t hs ht y - y)⟫_ℝ
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [h]
  · intro x
    have hcov : ⟪centredCovarianceShifted D k hk s t hs ht x, x⟫_ℝ =
        (1 - c) * ‖x‖ ^ 2 +
          c * ‖((D.Ufam t s)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := by
      change ⟪x + ((k : ℝ) / (N : ℝ)) • (centredSigmaShifted D s t hs ht x - x), x⟫_ℝ = _
      rw [inner_add_left, inner_smul_left, inner_sub_left, hsigma,
        real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]
      change _ = (1 - (k : ℝ) / (N : ℝ)) * ‖x‖ ^ 2 +
        (k : ℝ) / (N : ℝ) * ‖((D.Ufam t s)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2
      ring
    rw [hcov]
    have hx : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hUx : 0 ≤ ‖((D.Ufam t s)†) (x : Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 := sq_nonneg _
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc1) hx) (mul_nonneg hc0 hUx)

/-! ## The shifted particle laws' probability and TV support -/

/-- The triangular time domain `0 ≤ s ≤ t ≤ T` of the shifted remark
(TeX 158–162). -/
abbrev processTimeTriangle (T : ℝ) : Type :=
  {p : ℝ × ℝ // p.1 ∈ processTimeInterval T ∧ p.2 ∈ processTimeInterval T ∧ p.1 ≤ p.2}

lemma isProbabilityMeasure_timeShiftMarginalLaw {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0))
    (D : LinearisedData α T f) {N : ℕ} (S : ℝ → Config N → Config N)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    IsProbabilityMeasure (timeShiftMarginalLaw S f s t k hk) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  letI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    D.frame.isProbabilityMeasure_vlasovMeasure hprob hs
  haveI : IsProbabilityMeasure (initialProductLaw (f s) N) :=
    isProbabilityMeasure_initialProductLaw (inferInstance)
  haveI : IsProbabilityMeasure (timeShiftParticleLaw S f s t) := by
    unfold timeShiftParticleLaw pushforwardLaw
    infer_instance
  exact isProbabilityMeasure_firstKMarginal k hk

/-- The time-shifted `eq:TV` error at `0 ≤ s ≤ t ≤ T`, with `U_{t,s}` and
the shifted initial law `f_s^{⊗N}` (TeX 158–166). -/
noncomputable def timeShiftTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact |tvDistPaper (timeShiftMarginalLaw S f s t k hk) (productLaw f t k) -
    covarianceDistance B (centredCovarianceShifted D k hk s t
        (mem_profileTimeInterval_of_mem_processTimeInterval hs)
        (mem_profileTimeInterval_of_mem_processTimeInterval ht))
      (isCovarianceOperator_scaledSigmaShifted D k hk
        (mem_profileTimeInterval_of_mem_processTimeInterval hs)
        (mem_profileTimeInterval_of_mem_processTimeInterval ht))|

/-- The literal supremum of the shifted `eq:TV` error over
`0 ≤ s ≤ t ≤ T` and `1 ≤ k ≤ N` (TeX 158–166).  At `N = 0` the `k`-index
is empty and the real `sSup` is `0`. -/
noncomputable def timeShiftTVSupremum {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact sSup (Set.range (fun q : processTimeTriangle T ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} =>
    timeShiftTVError D B (S N) q.1.2.1 q.1.2.2.1 q.2.1 q.2.2.2))

/-- Every shifted `eq:TV` error is at most one, since both distances lie in
`[0,1]`; this also covers `N = 0` and `N = 1`. -/
theorem timeShiftTVError_le_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    timeShiftTVError D B S hs ht k hk ≤ 1 := by
  let _ := hprob
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hs' : s ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval hs
  have ht' : t ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval ht
  letI : IsProbabilityMeasure (vlasovMeasure f t) :=
    D.frame.isProbabilityMeasure_vlasovMeasure hprob ht'
  letI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    D.frame.isProbabilityMeasure_vlasovMeasure hprob hs'
  haveI : IsProbabilityMeasure (initialProductLaw (f s) N) :=
    isProbabilityMeasure_initialProductLaw (inferInstance)
  haveI : IsProbabilityMeasure (timeShiftParticleLaw S f s t) := by
    unfold timeShiftParticleLaw pushforwardLaw
    infer_instance
  haveI : IsProbabilityMeasure (timeShiftMarginalLaw S f s t k hk) :=
    isProbabilityMeasure_firstKMarginal k hk
  letI : IsProbabilityMeasure (productLaw f t k) :=
    isProbabilityMeasure_productLaw (D.frame.isProbabilityMeasure_vlasovMeasure hprob ht')
  letI : IsProbabilityMeasure (gaussianLaw B
      (centredCovarianceShifted D k hk s t hs' ht')
      (isCovarianceOperator_scaledSigmaShifted D k hk hs' ht')) :=
    (gaussianLaw_spec B (centredCovarianceShifted D k hk s t hs' ht')
      (isCovarianceOperator_scaledSigmaShifted D k hk hs' ht')).1
  letI : IsProbabilityMeasure (gaussianIdentityLaw B) :=
    (gaussianLaw_spec B (ContinuousLinearMap.id ℝ (centredL2 (vlasovMeasure f 0)))
      isCovarianceOperator_id).1
  have h₁ : tvDistPaper (timeShiftMarginalLaw S f s t k hk) (productLaw f t k) ≤ 1 :=
    tvDistPaper_le_one _ _
  have h₂ : covarianceDistance B (centredCovarianceShifted D k hk s t hs' ht')
      (isCovarianceOperator_scaledSigmaShifted D k hk hs' ht') ≤ 1 :=
    tvDistPaper_le_one _ _
  have h₁0 : 0 ≤ tvDistPaper (timeShiftMarginalLaw S f s t k hk) (productLaw f t k) :=
    tvDistPaper_nonneg _ _
  have h₂0 : 0 ≤ covarianceDistance B (centredCovarianceShifted D k hk s t hs' ht')
      (isCovarianceOperator_scaledSigmaShifted D k hk hs' ht') :=
    tvDistPaper_nonneg _ _
  unfold timeShiftTVError
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The range used by `timeShiftTVSupremum` is bounded above by one. -/
theorem timeShiftTVSupremum_bddAbove {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    BddAbove (Set.range (fun q : processTimeTriangle T ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} =>
        timeShiftTVError D B (S N) q.1.2.1 q.1.2.2.1 q.2.1 q.2.2.2)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  refine ⟨1, ?_⟩
  rintro y ⟨q, rfl⟩
  exact timeShiftTVError_le_one hprob D B (S N) q.1.2.1 q.1.2.2.1 q.2.1 q.2.2.2

/-- The shifted supremum at `N = 0` is empty and therefore vanishes under
the real `sSup` convention. -/
theorem timeShiftTVSupremum_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    timeShiftTVSupremum D B S 0 = 0 := by
  letI := D.finiteMeasure
  let _ : IsEmpty {k : ℕ // 1 ≤ k ∧ k ≤ 0} :=
    ⟨fun k => by
      have h : 1 ≤ 0 := k.2.1.trans k.2.2
      omega⟩
  unfold timeShiftTVSupremum
  rw [Set.range_eq_empty, Real.sSup_empty]


/-! ## The shifted Gaussian expression and its well-definedness -/

/-- The shifted Gaussian total-variation expression
`‖N_{I+(k/N)(Σ_{t,s}-I)} - N_I‖_TV` in `eq:TV` (TeX 148 and 158–166). -/
noncomputable def shiftedCovarianceDistance {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact covarianceDistance B (centredCovarianceShifted D k hk s t
      (mem_profileTimeInterval_of_mem_processTimeInterval hs)
      (mem_profileTimeInterval_of_mem_processTimeInterval ht))
    (isCovarianceOperator_scaledSigmaShifted D k hk
      (mem_profileTimeInterval_of_mem_processTimeInterval hs)
      (mem_profileTimeInterval_of_mem_processTimeInterval ht))

/-- For any linearised data (with no Hilbert–Schmidt hypothesis), every
shifted scaled covariance `I + (k/N)(Σ_{t,s} - I)` is a covariance operator,
its coordinate Gaussian laws exist on `ℕ → ℝ`, and the shifted Gaussian TV
expression is a genuine number in `[0,1]`. -/
theorem gaussianWellDefined_scaledSigmaShifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    IsCovarianceOperator (centredCovarianceShifted D k hk s t
      (mem_profileTimeInterval_of_mem_processTimeInterval hs)
      (mem_profileTimeInterval_of_mem_processTimeInterval ht)) ∧
    GaussianCoordinateLaw B.b
      (centredCovarianceShifted D k hk s t
        (mem_profileTimeInterval_of_mem_processTimeInterval hs)
        (mem_profileTimeInterval_of_mem_processTimeInterval ht))
      (gaussianLaw B
        (centredCovarianceShifted D k hk s t
          (mem_profileTimeInterval_of_mem_processTimeInterval hs)
          (mem_profileTimeInterval_of_mem_processTimeInterval ht))
        (isCovarianceOperator_scaledSigmaShifted D k hk
          (mem_profileTimeInterval_of_mem_processTimeInterval hs)
          (mem_profileTimeInterval_of_mem_processTimeInterval ht))) ∧
    0 ≤ shiftedCovarianceDistance D B k hk hs ht ∧
    shiftedCovarianceDistance D B k hk hs ht ≤ 1 := by
  letI := D.finiteMeasure
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  have ht' := mem_profileTimeInterval_of_mem_processTimeInterval ht
  have hC := isCovarianceOperator_scaledSigmaShifted D k hk hs' ht'
  have hspec := gaussianLaw_spec B
    (centredCovarianceShifted D k hk s t hs' ht') hC
  have hI : IsProbabilityMeasure (gaussianIdentityLaw B) :=
    (gaussianLaw_spec B (ContinuousLinearMap.id ℝ (centredL2 (vlasovMeasure f 0)))
      isCovarianceOperator_id).1
  refine ⟨hC, hspec, ?_, ?_⟩
  · unfold shiftedCovarianceDistance
    exact tvDistPaper_nonneg _ _
  · unfold shiftedCovarianceDistance
    haveI : IsProbabilityMeasure
        (gaussianLaw B (centredCovarianceShifted D k hk s t hs' ht') hC) := hspec.1
    haveI : IsProbabilityMeasure (gaussianIdentityLaw B) := hI
    exact tvDistPaper_le_one _ _

/-- Component of `remark_gaussianWellDefined`: the shifted scaled covariance
`I + (k/N)(Σ_{t,s} - I)` is a covariance operator, without any
Hilbert–Schmidt hypothesis. -/
theorem remark_gaussianWellDefined_operator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2)
    (hbase : BaseProfile α T f)
    (P : LinearisedPropagatorData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) P.finiteMeasure)
    {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hst : s ≤ t) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
    let D := LinearisedData.ofPropagatorData P
    IsCovarianceOperator (centredCovarianceShifted D k hk s t
      (mem_profileTimeInterval_of_mem_processTimeInterval hs)
      (mem_profileTimeInterval_of_mem_processTimeInterval ht)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
  dsimp only
  exact (gaussianWellDefined_scaledSigmaShifted (LinearisedData.ofPropagatorData P)
    B k hk hs ht).1

/-- Component of `remark_gaussianWellDefined`: the coordinate Gaussian law
on `ℕ → ℝ` exists and is a probability measure. -/
theorem remark_gaussianWellDefined_law {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2)
    (hbase : BaseProfile α T f)
    (P : LinearisedPropagatorData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) P.finiteMeasure)
    {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hst : s ≤ t) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
    let D := LinearisedData.ofPropagatorData P
    let hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
    let ht' := mem_profileTimeInterval_of_mem_processTimeInterval ht
    let C := centredCovarianceShifted D k hk s t hs' ht'
    let hC := isCovarianceOperator_scaledSigmaShifted D k hk hs' ht'
    GaussianCoordinateLaw B.b C (gaussianLaw B C hC) ∧
      IsProbabilityMeasure (gaussianLaw B C hC) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
  dsimp only
  have h := gaussianWellDefined_scaledSigmaShifted (LinearisedData.ofPropagatorData P)
    B k hk hs ht
  exact ⟨h.2.1, h.2.1.1⟩

/-- Component of `remark_gaussianWellDefined`: the Gaussian TV expression
`‖N_{I+(k/N)(Σ_{t,s}-I)} - N_I‖_TV` is a genuine number in `[0,1]`. -/
theorem remark_gaussianWellDefined_distance {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2)
    (hbase : BaseProfile α T f)
    (P : LinearisedPropagatorData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) P.finiteMeasure)
    {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hst : s ≤ t) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
    let D := LinearisedData.ofPropagatorData P
    0 ≤ shiftedCovarianceDistance D B k hk hs ht ∧
      shiftedCovarianceDistance D B k hk hs ht ≤ 1 := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
  dsimp only
  have h := gaussianWellDefined_scaledSigmaShifted (LinearisedData.ofPropagatorData P)
    B k hk hs ht
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- **Gaussian well-definedness in the full range `1 < α < 2`** (TeX
163–165).  The data are the finite-Schur propagator data
`P : LinearisedPropagatorData α T f` (with `P.kernel_schur` and
`P.kernel_centred`); no Hilbert–Schmidt or `eq:strong` assumption is used,
and the particle theorem's bound `α ≤ 1.927` is not imposed. -/
theorem remark_gaussianWellDefined {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α < 2)
    (hbase : BaseProfile α T f)
    (P : LinearisedPropagatorData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) P.finiteMeasure)
    {N : ℕ} (k : ℕ) (hk : k ≤ N)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hst : s ≤ t) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
    let D := LinearisedData.ofPropagatorData P
    let hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
    let ht' := mem_profileTimeInterval_of_mem_processTimeInterval ht
    let C := centredCovarianceShifted D k hk s t hs' ht'
    let hC := isCovarianceOperator_scaledSigmaShifted D k hk hs' ht'
    IsCovarianceOperator C ∧
    GaussianCoordinateLaw B.b C (gaussianLaw B C hC) ∧
    0 ≤ shiftedCovarianceDistance D B k hk hs ht ∧
    shiftedCovarianceDistance D B k hk hs ht ≤ 1 := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := P.finiteMeasure
  dsimp only
  exact gaussianWellDefined_scaledSigmaShifted (LinearisedData.ofPropagatorData P)
    B k hk hs ht


/-- At `s = 0` the shifted `eq:TV` error is exactly the `theo:main` error;
this checks that the time-shifted statements extend B01 without changing it. -/
lemma timeShiftTVError_zero_eq_mainTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N) {t : ℝ}
    (ht : t ∈ processTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    timeShiftTVError D B S ⟨le_rfl, ht.1.trans ht.2⟩ ht k hk =
      mainTVError D B S t (mem_profileTimeInterval_of_mem_processTimeInterval ht) k hk := by
  letI := D.finiteMeasure
  unfold timeShiftTVError mainTVError
  dsimp only [shiftedCovarianceDistance, covarianceDistance]
  rw [timeShiftMarginalLaw_zero]
  rfl

/-! ## Remark 2: time-shifted assertions (explicit OPEN analytic nodes) -/

/-- **OPEN (analytic).** Time-shifted `eq:TV` uniformly for `0 ≤ s ≤ t ≤ T`
with `U_{t,s}` in place of `U_t` and initial law `f_s^{⊗N}`
(TeX 158–161).  The Gaussian expression uses the shifted covariance
`I + (k/N)(Σ_{t,s} - I)` with `Σ_{t,s} = U_{t,s}U_{t,s}^*`. -/
theorem remark_timeShift_tv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    Tendsto (timeShiftTVSupremum D B S) atTop (𝓝 0) := by
  let _ := D.finiteMeasure
  let W := chosenIsonormalData (Lp ℝ 2 (vlasovMeasure f 0))
  let res := fun t ht => Classical.choice
    (exists_A_t_spectralResolution hα1 hαmax hbase hstrong D (t := t) ht)
  let P : ProofsB.VarSupExperiment hbase := ⟨S, _hS, D, W, res⟩
  have h : P.Joint := joint_of_process hα1 hαmax hbase hstrong P
  let X (n : ℕ) := processTimeTriangle T × {j : ℕ // 1 ≤ j ∧ j ≤ n}
  let s (n : ℕ) (q : X n) : processTimeInterval T := ⟨_,q.1.2.1⟩
  let t (n : ℕ) (q : X n) : processTimeInterval T := ⟨_,q.1.2.2.1⟩
  let k (n : ℕ) (q : X n) := q.2.1
  have hk (n : ℕ) (q : X n) : k n q ≤ n := q.2.2.2
  have hs (n : ℕ) (q : X n) := mem_profileTimeInterval_of_mem_processTimeInterval (s n q).2
  have ht (n : ℕ) (q : X n) := mem_profileTimeInterval_of_mem_processTimeInterval (t n q).2
  let A (n : ℕ) (q : X n) := centredSigmaShifted D (s n q) (t n q) (hs n q) (ht n q)
  let ρ (n : ℕ) (q : X n) := gaussianLaw B (centredCovarianceShifted D (k n q) (hk n q)
    (s n q) (t n q) (hs n q) (ht n q))
    (isCovarianceOperator_scaledSigmaShifted D (k n q) (hk n q) (hs n q) (ht n q))
  exact ProofsB.varSup_uniform_tv P h s t k hk B A (fun _ _ _ => rfl)
    ρ (gaussianIdentityLaw B) (fun _ _ => gaussianLaw_spec B _ _)
    (gaussianLaw_spec B _ isCovarianceOperator_id)

/-- **OPEN (analytic).** Uniform mutual contiguity for independent sampling
from `f_s` and arbitrary sequences `0 ≤ s_N ≤ t_N ≤ T` (TeX 159–161). -/
theorem remark_timeShift_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    (s t : ℕ → ℝ) (hs : ∀ N, s N ∈ processTimeInterval T)
    (ht : ∀ N, t N ∈ processTimeInterval T) (hst : ∀ N, s N ≤ t N)
    (A : (N : ℕ) → Set (Config N)) (hA : ∀ N, MeasurableSet (A N)) :
    Tendsto (fun N : ℕ =>
      (timeShiftParticleLaw (S N) f (s N) (t N)).real (A N)) atTop (𝓝 0) ↔
    Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0) := by
  exact ProofsB.varSup_shift_contiguity @theorem_main_contiguity hα1 hαmax hbase hstrong S _hS s t hs ht hst A hA

/-- **OPEN (analytic).** Necessity of `k = o(N)` for the shifted marginal TV
distance at every fixed `0 ≤ s < t ≤ T` (TeX 161–162). -/
theorem remark_timeShift_necessity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hst : s < t) (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N) :
    Tendsto (fun N : ℕ => tvDistPaper
      (timeShiftMarginalLaw (S N) f s t (k N) (hk N))
      (productLaw f t (k N))) atTop (𝓝 0) →
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  exact ProofsB.varSup_shift_fixed @theorem_main_dichotomy hα1 hαmax hbase hstrong S _hS hs ht hst k hk

/-- **OPEN (analytic).** Uniform necessity of `k = o(N)` when the time gap
`t - s` is bounded away from zero: for every `δ > 0` and every sequence
`0 ≤ s_N ≤ t_N ≤ T` with `δ ≤ t_N - s_N` (TeX 161–162). -/
theorem remark_timeShift_necessity_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow α (S N))
    {δ : ℝ} (hδ : 0 < δ)
    (s t : ℕ → ℝ) (hs : ∀ N, s N ∈ processTimeInterval T)
    (ht : ∀ N, t N ∈ processTimeInterval T) (hgap : ∀ N, δ ≤ t N - s N)
    (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N) :
    Tendsto (fun N : ℕ => tvDistPaper
      (timeShiftMarginalLaw (S N) f (s N) (t N) (k N) (hk N))
      (productLaw f (t N) (k N))) atTop (𝓝 0) →
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  intro htv
  have ha : 1 < α ∧ α < 2 := ⟨hα1,hαmax.trans_lt (by norm_num [maxSubcriticalAlpha])⟩
  obtain ⟨P⟩ := exists_linearisedPropagatorData ⟨ha.1,ha.2.trans (by norm_num)⟩ hbase
  let D := LinearisedData.ofPropagatorData P
  let _ := D.finiteMeasure
  obtain ⟨B⟩ := exists_countableCentredBasis hbase
  let C (a b : processTimeInterval T) := centredSigmaShifted D a b
    (mem_profileTimeInterval_of_mem_processTimeInterval a.2)
    (mem_profileTimeInterval_of_mem_processTimeInterval b.2)
  let ν (n : ℕ) := gaussianLaw B
    (centredCovarianceShifted D (k n) (hk n) (s n) (t n)
      (mem_profileTimeInterval_of_mem_processTimeInterval (hs n))
      (mem_profileTimeInterval_of_mem_processTimeInterval (ht n)))
    (isCovarianceOperator_scaledSigmaShifted D (k n) (hk n)
      (mem_profileTimeInterval_of_mem_processTimeInterval (hs n))
      (mem_profileTimeInterval_of_mem_processTimeInterval (ht n)))
  refine ProofsB.varSup_shift_necessary hbase ha D B s t hs ht hδ hgap k hk C
    (fun _ _ _ => rfl) ν (gaussianIdentityLaw B)
    (fun n => gaussianLaw_spec B _ _) (gaussianLaw_spec B _ isCovarianceOperator_id) ?_
  let E (n : ℕ) (q : processTimeTriangle T × {j : ℕ // 1 ≤ j ∧ j ≤ n}) :=
    timeShiftTVError D B (S n) q.1.2.1 q.1.2.2.1 q.2.1 q.2.2.2
  refine ProofsB.varSup_shift_error_sup _ (fun n => tvDistPaper (ν n) (gaussianIdentityLaw B))
    E k htv (remark_timeShift_tv hα1 hαmax hbase hstrong S _hS D B)
    (timeShiftTVSupremum_bddAbove (isProbabilityMeasure_vlasovMeasure_zero hbase) D B S) ?_
  intro n hn
  exact ⟨(⟨(s n,t n),hs n,ht n,by linarith [hgap n]⟩,⟨k n,hn,hk n⟩),rfl⟩

/-- **Remark 2 (`remark_timeShift`, TeX 158–162): shifted assertion.**
Under the hypotheses of `theo:main`, for independent sampling from `f_s`:

* `eq:TV` holds uniformly for `0 ≤ s ≤ t ≤ T` with `U_{t,s}` in place of
  `U_t` and with `f_s^{⊗N}` as the initial law;
* mutual contiguity holds uniformly for `0 ≤ s ≤ t ≤ T`, for arbitrary
  time sequences `s_N ≤ t_N` in `[0,T]`;
* necessity of `k = o(N)` holds for fixed `s < t`, and uniformly when
  `t - s` is bounded away from zero.

The Gaussian well-definedness part of the remark in the full range
`1 < α < 2` is `remark_gaussianWellDefined`, kept separate as in `PLAN.md`
B02.  The four component theorems above are explicit Phase-2 OPEN nodes;
no proof is supplied in the paper's remark. -/
theorem remark_timeShift {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    Tendsto (timeShiftTVSupremum D B S) atTop (𝓝 0) ∧
    (∀ (s t : ℕ → ℝ), (∀ N, s N ∈ processTimeInterval T) →
      (∀ N, t N ∈ processTimeInterval T) → (∀ N, s N ≤ t N) →
      ∀ (A : (N : ℕ) → Set (Config N)), (∀ N, MeasurableSet (A N)) →
        (Tendsto (fun N : ℕ =>
          (timeShiftParticleLaw (S N) f (s N) (t N)).real (A N)) atTop (𝓝 0) ↔
        Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0))) ∧
    (∀ {s t : ℝ}, s ∈ processTimeInterval T → t ∈ processTimeInterval T → s < t →
      ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
        Tendsto (fun N : ℕ => tvDistPaper
          (timeShiftMarginalLaw (S N) f s t (k N) (hk N))
          (productLaw f t (k N))) atTop (𝓝 0) →
        (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ))) ∧
    (∀ {δ : ℝ}, 0 < δ →
      ∀ (s t : ℕ → ℝ), (∀ N, s N ∈ processTimeInterval T) →
      (∀ N, t N ∈ processTimeInterval T) →
      (∀ N, δ ≤ t N - s N) →
      ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
        Tendsto (fun N : ℕ => tvDistPaper
          (timeShiftMarginalLaw (S N) f (s N) (t N) (k N) (hk N))
          (productLaw f (t N) (k N))) atTop (𝓝 0) →
        (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact remark_timeShift_tv hα1 hαmax hbase hstrong S hS D B
  · intro s t hs ht hst A hA
    exact remark_timeShift_contiguity hα1 hαmax hbase hstrong S hS s t hs ht hst A hA
  · intro s t hs ht hst k hk
    exact remark_timeShift_necessity hα1 hαmax hbase hstrong S hS hs ht hst k hk
  · intro δ hδ s t hs ht hgap k hk
    exact remark_timeShift_necessity_uniform hα1 hαmax hbase hstrong S hS hδ s t hs ht hgap k hk

end RieszChaos
