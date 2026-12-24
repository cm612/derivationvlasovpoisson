module

public import RieszChaos.Main.TheoremMain
public import RieszChaos.Main.TheoremOverlap
public import RieszChaos.Main.TheoremProcess

/-!
# Product estimates for densities with zeros (`cor:zero`)

This module states Corollary 11 (`cor:zero`) of
`Coulomb-subcritical-rev1.tex`, TeX 2045–2056.  `FlatProfile` removes the
strict positivity and bounded-log-derivative assumptions of `BaseProfile` and
records `eq:flat` for the initial density.  The globally defined
`velocityScore` is zero on `{f_s=0}`.

The subcritical conclusions are `eq:TV`, mutual contiguity, and the empirical
field part of `theo:process`; the Coulomb conclusion is `eq:overlap`.  No
likelihood convergence or strict positivity of a limiting distance is
asserted.  The empirical path and its continuous Gaussian modification are
constructed separately from the likelihood path, so no hidden regularity at
zeros is introduced.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

namespace RieszChaos

/-! ## Nonnegative profiles satisfying `eq:flat` -/

/-- A nonnegative classical Vlasov solution, uniformly Schwartz on
`[0,T+1]`, with initial mass one and the flatness estimate `eq:flat`:
every positive-order initial phase derivative is bounded by a constant times
`f_in^{1-λ}`, for every `0 < λ < 1`. -/
structure FlatProfile (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  nonnegative : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ f t z
  classical : IsClassicalVlasovOnInterval α T f
  schwartz : UniformSchwartz T f
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1
  flat : ∀ n : ℕ, 0 < n → ∀ ell : ℝ, ell ∈ Set.Ioo 0 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f 0) z‖ ≤ C * f 0 z ^ (1 - ell)

/-- **Non-vacuity node (flat profiles).**  Gaussian data and the smooth
compactly supported example of TeX 2058–2061 satisfy `FlatProfile`. -/
theorem exists_flatProfile (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    ∃ (T : ℝ) (f : ℝ → Phase → ℝ), 0 < T ∧ FlatProfile α T f := by
  sorry

/-- A flat profile gives a probability measure at time zero. -/
theorem FlatProfile.isProbabilityMeasure_vlasovMeasure_zero {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    exact ⟨le_rfl, by linarith [hf.hT]⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := hf.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact hf.nonnegative 0 h0 z
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hf.initial_mass_one]
  simp

/-- The initial product law of a flat profile is a probability measure. -/
theorem isProbabilityMeasure_initialProductLaw_of_flat {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := by
  apply isProbabilityMeasure_initialProductLaw
  apply isProbabilityMeasure_oneParticleMeasure
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
      exact ⟨le_rfl, by linarith [hf.hT]⟩
    exact hf.classical.integrable 0 h0
  · intro z
    exact hf.nonnegative 0 (by exact ⟨le_rfl, by linarith [hf.hT]⟩) z
  · exact hf.initial_mass_one

/-- **Open existence node (flat linearised data).** For
`1 < α ≤ maxSubcriticalAlpha`, the zero-density approximation argument gives
the Vlasov frame, propagator and constant/average action needed by the
subcritical statements. Spectral resolutions, where required, are separate
nodes and are not fields of `LinearisedData`. -/
theorem exists_linearisedData_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) : Nonempty (LinearisedData α T f) := by
  sorry

/-- **Open existence node (flat centred basis).**  A flat initial density is
continuous and has mass one, hence is positive on an open set; its centred
`L²` space has a countable orthonormal basis. -/
theorem exists_countableCentredBasis_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    Nonempty (CountableCentredBasis (vlasovMeasure f 0)) := by
  sorry

/-! ## `eq:TV` and mutual contiguity -/

/-- The flat-profile error in `eq:TV`. -/
noncomputable def zeroTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact |tvDistPaper (marginalLaw S (f 0) t k hk) (productLaw f t k) -
    covarianceDistance B
      (centredCovariance D k hk t ht)
      (isCovarianceOperator_scaledSigma D k hk t ht)|

/-- The flat-profile error at a time in `[0,T]`. -/
noncomputable def zeroProcessTVError {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    {t : ℝ} (ht : t ∈ processTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact zeroTVError D B S t
    (mem_profileTimeInterval_of_mem_processTimeInterval ht) k hk

/-- The literal uniform error in the flat-profile `eq:TV`. -/
noncomputable def zeroTVSupremum {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure; ℝ := by
  letI := D.finiteMeasure
  exact sSup (Set.range (fun q : (processTimeInterval T) ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} =>
    zeroProcessTVError D B (S N) q.1.2 q.2.1 q.2.2.2))

/-- Every flat-profile `eq:TV` error is at most one, since both distances
lie in `[0,1]`. -/
theorem zeroTVError_le_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    {N : ℕ} (S : ℝ → Config N → Config N)
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (k : ℕ) (hk : k ≤ N) :
    zeroTVError D B S t ht k hk ≤ 1 := by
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
  unfold zeroTVError
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The range used by `zeroTVSupremum` is bounded above by one. -/
theorem zeroTVSupremum_bddAbove {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hprob : IsProbabilityMeasure (vlasovMeasure f 0))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) (N : ℕ) :
    BddAbove (Set.range (fun q : (processTimeInterval T) ×
      {k : ℕ // 1 ≤ k ∧ k ≤ N} => zeroProcessTVError D B (S N) q.1.2 q.2.1 q.2.2.2)) := by
  refine ⟨1, ?_⟩
  rintro y ⟨q, rfl⟩
  exact zeroTVError_le_one hprob D B (S N) q.1.1 (mem_profileTimeInterval_of_mem_processTimeInterval q.1.2) q.2.1 q.2.2.2

/-- The subcritical TV formula as a reusable proposition. -/
def ZeroTVFormula {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  Tendsto (zeroTVSupremum D B S) atTop (𝓝 0)

/-- Mutual contiguity as a reusable proposition. -/
def ZeroMutualContiguity (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ (t : ℕ → ℝ), (∀ N, t N ∈ processTimeInterval T) →
    ∀ (A : (N : ℕ) → Set (Config N)), (∀ N, MeasurableSet (A N)) →
      (Tendsto (fun N : ℕ =>
        (particleLaw (S N) (f 0) (t N)).real (A N)) atTop (𝓝 0) ↔
      Tendsto (fun N : ℕ => (productLaw f (t N) N).real (A N)) atTop (𝓝 0))

/-- The flat-profile `eq:TV` (TeX 2051–2053). -/
theorem corollary_zero_tv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure) :
    ZeroTVFormula D B S := by
  sorry

/-- Mutual contiguity for flat profiles (TeX 2051–2053). -/
theorem corollary_zero_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) : ZeroMutualContiguity T f S := by
  sorry

/-! ## Empirical field conclusions, without the likelihood -/

/-- The empirical-only continuous path uses the same collision-safe field
component as `theo:process`. -/
noncomputable def zeroEmpiricalPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 < T) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) (Z : Config N) :
    C(processTimeInterval T, Fin m → ℝ) :=
  processFieldPath hT D S hS φ Z

/-- The empirical-only Gaussian value at time `t`. -/
noncomputable def zeroEmpiricalLimitAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (ω : W.Ω)
    (t : processTimeInterval T) : Fin m → ℝ := by
  letI : MeasurableSpace W.Ω := W.mΩ
  exact fun k : Fin m => W.W (adjointTestClass D (φ k) t.1) ω

/-- A continuous modification of the empirical-only Gaussian path. -/
structure ZeroEmpiricalLimitModel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T) where
  path : W.Ω → C(processTimeInterval T, Fin m → ℝ)
  measurable : letI : MeasurableSpace W.Ω := W.mΩ; Measurable path
  ae_eq : letI : MeasurableSpace W.Ω := W.mΩ
    ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
      path ω t = zeroEmpiricalLimitAt D W φ ω t

/-- **Open existence node (flat-profile continuous adjoint representative).**
The zero-density approximation gives a jointly continuous bounded
representative of `U_t^*φ_t`. This is the flat-profile counterpart of
`exists_adjointRepresentative`, and its hypotheses are exactly those of the
subcritical zero-density corollaries. -/
theorem exists_adjointRepresentative_flat {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (D : LinearisedData α T f) (φ : ProcessTest f T) :
    Nonempty (AdjointRepresentative D φ) := by
  sorry

/-- **Open existence node (empirical continuous modification).** -/
theorem exists_zeroEmpiricalLimitModel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T) :
    Nonempty (ZeroEmpiricalLimitModel D W φ) := by
  sorry

/-- The empirical limiting path-valued random variable determined by an
arbitrary continuous modification `L`. -/
noncomputable def zeroEmpiricalLimitPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (L : ZeroEmpiricalLimitModel D W φ) (ω : W.Ω) :
    C(processTimeInterval T, Fin m → ℝ) :=
  L.path ω

/-- The empirical-field conclusions of `theo:process` for flat profiles,
with no likelihood component. -/
def ZeroEmpiricalConclusion {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) : Prop :=
  letI : MeasurableSpace W.Ω := W.mΩ
  haveI : IsProbabilityMeasure W.μ := W.prob
  letI : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    fun N => isProbabilityMeasure_initialProductLaw_of_flat hf N
  TendstoInDistribution
      (fun (N : ℕ) (Z : Config N) => zeroEmpiricalPath hf.hT D (S N) (hS N) φ Z)
      atTop (fun ω => zeroEmpiricalLimitPath D W φ L ω)
      (fun N => initialProductLaw (f 0) N) W.μ ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun N : ℕ => initialProductLaw (f 0) N
        {Z : Config N | ∃ t ∈ processTimeInterval T, ∃ k : Fin m,
          ε < |processResidualValue D (S N) (φ k) (ψ k) t Z|})
      atTop (𝓝 0)

/-- The empirical-field part of `cor:zero` (TeX 2051–2053). -/
theorem corollary_zero_process {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ZeroEmpiricalConclusion hf S hS φ D W L ψ := by
  sorry

/-! ## Coulomb overlap and the packaged corollary -/

/-- `eq:overlap` at `α = 2`, as a reusable proposition. -/
def ZeroOverlapEstimate (T : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (S : ℝ → Config N → Config N),
      IsRieszParticleFlow 2 S →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
          C * (N : ℝ) ^ ε * overlapError N (t - s)

/-- The Coulomb overlap estimate for flat profiles (TeX 2053–2054). -/
theorem corollary_zero_overlap {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile 2 T f) : ZeroOverlapEstimate T f := by
  sorry

/-- The three subcritical conclusions packaged together. -/
def ZeroSubcriticalConclusion {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) : Prop :=
  ZeroTVFormula D B S ∧ ZeroMutualContiguity T f S ∧
    ZeroEmpiricalConclusion hf S hS φ D W L ψ

/-- The subcritical form of `cor:zero`. -/
theorem corollary_zero_subcritical {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ZeroSubcriticalConclusion hf S hS φ D B W L ψ := by
  exact ⟨corollary_zero_tv hα1 hαmax hf S hS D B,
    corollary_zero_contiguity hα1 hαmax hf S hS,
    corollary_zero_process hα1 hαmax hf S hS φ D W L ψ⟩

/-- Corollary 11 (`cor:zero`) of `Coulomb-subcritical-rev1.tex`.
For either `α ≤ maxSubcriticalAlpha` or `α = 2`, the corresponding
subcritical conclusions or Coulomb overlap estimate hold.  There is no
likelihood or strict-distance assertion. -/
theorem corollary_zero {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (_hαrange : α ≤ maxSubcriticalAlpha ∨ α = 2)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k)) :
    ((hαmax : α ≤ maxSubcriticalAlpha) →
        ZeroSubcriticalConclusion hf S hS φ D B W L ψ) ∧
      (α = 2 → ZeroOverlapEstimate T f) := by
  constructor
  · intro hαmax
    exact corollary_zero_subcritical hα1 hαmax hf S hS φ D B W L ψ
  · intro hα2
    subst α
    exact corollary_zero_overlap hf

end RieszChaos
