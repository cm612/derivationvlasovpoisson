module

public import RieszChaos.ProofsB.ZeroSub.ZsbEndpoint
public import RieszChaos.ProofsB.ZeroSub.ZsbCut

/-! # Removing both endpoint perturbations, TeX 2147–2152 -/
@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {S : (N : ℕ) → ℝ → Config N → Config N}

/-- The covariance is that of the original profile. Only the laws vary. -/
def ZsbProjected (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (F : ℕ → ℝ → Phase → ℝ) (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  letI := D.finiteMeasure
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t : processTimeInterval T,
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N,
    let ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
    |tvDistPaper (marginalLaw (S N) (F N 0) t k hk) (productLaw (F N) t k) -
      covarianceDistance B (centredCovariance D k hk t ht)
        (isCovarianceOperator_scaledSigma D k hk t ht)| ≤ ε

def ZsbContiguous (T : ℝ) (F : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ t : ℕ → ℝ, (∀ N, t N ∈ processTimeInterval T) →
    ∀ A : (N : ℕ) → Set (Config N), (∀ N, MeasurableSet (A N)) →
      (Tendsto (fun N => (particleLaw (S N) (F N 0) (t N)).real (A N)) atTop (𝓝 0) ↔
       Tendsto (fun N => (productLaw (F N) (t N) N).real (A N)) atTop (𝓝 0))

theorem zsb_eta_small : Tendsto (fun N : ℕ => (N : ℝ) * zovEta N) atTop (𝓝 0) := by
  have hn (N : ℕ) := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (zovEta_nonneg N)
  exact squeeze_zero hn (fun N => (le_add_of_nonneg_right (hn N)).trans (zov_eta_mass N))
    (tendsto_const_div_atTop_nhds_zero_nat 2)

theorem zsb_initial_tv (H : ZsbFamily α T f F (rieszField α f)) :
    Tendsto (fun N => tvDistPaper (initialProductLaw (f 0) N)
      (initialProductLaw (F N 0) N)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => tvDistPaper_nonneg _ _) (fun N => ?_) zsb_eta_small
  rw [tvDistPaper_comm]
  exact H.coupling N N 0 (zov_zero_mem H.hT)

theorem zsb_remove_tv (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (hS : ∀ N, IsRieszParticleFlow α (S N)) (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (h : ZsbProjected D B F S) : ZeroTVFormula D B S := by
  letI := D.finiteMeasure
  unfold ZeroTVFormula zeroTVSupremum
  refine zsb_uniform_sup _ (fun _ _ => abs_nonneg _) ?_
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually_lt_const
      (show 0 < ε/2 by positivity)] with N hN he
  rintro ⟨t,k,hk₁,hk⟩
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have h0 := zov_zero_mem hf.hT
  haveI := isProbabilityMeasure_initialProductLaw_of_flat hf N
  haveI := zz_init_prob (H.prob N 0 h0) N
  haveI := isProbabilityMeasure_particleLaw (fin := f 0) inferInstance (S N) t
  haveI := isProbabilityMeasure_particleLaw (fin := F N 0) inferInstance (S N) t
  haveI : IsProbabilityMeasure (marginalLaw (S N) (f 0) t k hk) :=
    isProbabilityMeasure_firstKMarginal k hk
  haveI : IsProbabilityMeasure (marginalLaw (S N) (F N 0) t k hk) :=
    isProbabilityMeasure_firstKMarginal k hk
  haveI : IsProbabilityMeasure (productLaw (F N) t k) := zz_init_prob (H.prob N t ht) k
  haveI : IsProbabilityMeasure (productLaw f t k) :=
    isProbabilityMeasure_productLaw
      (D.frame.isProbabilityMeasure_vlasovMeasure hf.isProbabilityMeasure_vlasovMeasure_zero ht)
  have h₁ := (zsb_marginal_change (hS N) (F N 0) (f 0) t k hk).trans (H.coupling N N 0 h0)
  have h₂ := (H.coupling N k t ht).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hk) (zovEta_nonneg N))
  exact (zsb_tv_change _ _ _ _ _).trans ((add_le_add (hN t k hk₁ hk)
    ((add_le_add h₁ h₂).trans (zov_eta_mass N))).trans (by linarith))

theorem zsb_remove_contiguity (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (h : ZsbContiguous T F S) : ZeroMutualContiguity T f S := by
  intro t ht A hA
  have ht' := fun N => mem_profileTimeInterval_of_mem_processTimeInterval (ht N)
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    isProbabilityMeasure_initialProductLaw_of_flat hf
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (F N 0) N) :=
    fun N => zz_init_prob (H.prob N 0 (zov_zero_mem H.hT)) N
  letI : ∀ N, IsProbabilityMeasure (particleLaw (S N) (f 0) (t N)) :=
    fun N => isProbabilityMeasure_particleLaw inferInstance _ _
  letI : ∀ N, IsProbabilityMeasure (particleLaw (S N) (F N 0) (t N)) :=
    fun N => isProbabilityMeasure_particleLaw inferInstance _ _
  letI : ∀ N, IsProbabilityMeasure (productLaw (F N) (t N) N) :=
    fun N => zz_init_prob (H.prob N _ (ht' N)) N
  letI : ∀ N, IsProbabilityMeasure (productLaw f (t N) N) :=
    fun N => isProbabilityMeasure_productLaw
      (D.frame.isProbabilityMeasure_vlasovMeasure hf.isProbabilityMeasure_vlasovMeasure_zero (ht' N))
  have h₁ : Tendsto (fun N => tvDistPaper (particleLaw (S N) (f 0) (t N))
      (particleLaw (S N) (F N 0) (t N))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => tvDistPaper_nonneg _ _)
      (fun N => zer_tv_map _ _ ((hS N).measurable (t N))) (zsb_initial_tv H)
  have h₂ : Tendsto (fun N => tvDistPaper (productLaw (F N) (t N) N)
      (productLaw f (t N) N)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => tvDistPaper_nonneg _ _)
      (fun N => H.coupling N N _ (ht' N)) zsb_eta_small
  exact (zsb_real_transfer h₁ A hA).trans
    ((h t ht A hA).trans (zsb_real_transfer h₂ A hA))

/-- The paths and test representatives are the frozen ones. Coupling acts
on the sample law, including on the possibly nonmeasurable residual event. -/
def ZsbEmpirical (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k, AdjointRepresentative D (φ k)) : Prop :=
  letI := W.mΩ
  letI := W.prob
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (F N 0) N) :=
    fun N => zz_init_prob (H.prob N 0 (zov_zero_mem H.hT)) N
  TendstoInDistribution (fun N => zeroEmpiricalPath hf.hT D (S N) (hS N) φ)
      atTop (zeroEmpiricalLimitPath D W φ L) (fun N => initialProductLaw (F N 0) N) W.μ ∧
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun N => initialProductLaw (F N 0) N {z | ∃ t ∈ processTimeInterval T, ∃ k,
        ε < |processResidualValue D (S N) (φ k) (ψ k) t z|}) atTop (𝓝 0)

theorem zsb_remove_empirical (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (hS : ∀ N, IsRieszParticleFlow α (S N)) {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ) (ψ : ∀ k, AdjointRepresentative D (φ k))
    (h : ZsbEmpirical hf H S hS φ D W L ψ) : ZeroEmpiricalConclusion hf S hS φ D W L ψ := by
  letI := W.mΩ
  letI := W.prob
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    isProbabilityMeasure_initialProductLaw_of_flat hf
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (F N 0) N) :=
    fun N => zz_init_prob (H.prob N 0 (zov_zero_mem H.hT)) N
  exact ⟨zsb_distribution_transfer (zsb_initial_tv H)
    (fun N => zsb_field_measurable hf.hT D _ (hS N) φ) h.1,
    fun ε hε => zsb_outer_transfer (zsb_initial_tv H) _ (h.2 ε hε)⟩

#print axioms zsb_eta_small
#print axioms zsb_initial_tv
#print axioms zsb_remove_tv
#print axioms zsb_remove_contiguity
#print axioms zsb_remove_empirical

end RieszChaos.ProofsB
