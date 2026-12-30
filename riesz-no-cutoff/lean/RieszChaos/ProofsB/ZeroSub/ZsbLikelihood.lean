module

public import RieszChaos.ProofsB.ZeroSub.ZsbEndpoint
public import RieszChaos.ProofsB.VarSup.LikelihoodIneq
public import RieszChaos.ProofsB.VarSup.LikelihoodConclude
public import RieszChaos.ProofsB.VarSup.LaplaceLimit

/-! # Contiguity for a triangular array from convergence of the mixture likelihood -/
@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

/-- Minimal one-row assumptions. For zero particles no positivity is required. -/
structure ZsbRow (T : ℝ) (f : ℝ → Phase → ℝ) (n : ℕ) : Prop where
  hT : 0 < T
  meas : ∀ t ∈ profileTimeInterval T, Measurable (f t)
  pos : 1 ≤ n → ∀ t ∈ profileTimeInterval T, ∀ z, 0 < f t z
  prob : ∀ t ∈ profileTimeInterval T, ZerProbDens (f t)

theorem ZsbRow.initial {T : ℝ} {f : ℝ → Phase → ℝ} {n : ℕ} (hf : ZsbRow T f n) :
    IsProbabilityMeasure (initialProductLaw (f 0) n) :=
  isProbabilityMeasure_initialProductLaw
    (zer_oneParticle_isProb _ (hf.prob 0 ⟨le_rfl, by linarith [hf.hT]⟩))

/-- Weighting the initial law by the exponential of the negative path
log-likelihood gives the product law after applying the particle flow. -/
theorem zsb_likelihood_law {α T : ℝ} {f : ℝ → Phase → ℝ}
    {N : ℕ} (hf : ZsbRow T f N) {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow α S) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ((initialProductLaw (f 0) N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t z)))).map
      (S t) = productLaw f t N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hw : (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t z))) =
        (1 : Config 0 → ℝ≥0∞) := by
      funext z
      simp [pathLogRatio, Pi.one_apply]
    rw [hw, withDensity_one]
    unfold initialProductLaw productLaw productMeasure
    rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.map_dirac' (hS.measurable t)]
    congr 1
    exact Subsingleton.elim _ _
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hm0 := hf.meas 0 h0
  have hmt := hf.meas t ht
  let d₀ : Config N → ℝ := productDensity (f 0)
  let dₜ : Config N → ℝ := productDensity (f t)
  let w (Z : Config N) := ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t Z))
  have hd₀ : Measurable d₀ :=
    Finset.measurable_prod _ fun i _ => hm0.comp (measurable_pi_apply i)
  have hdₜ : Measurable dₜ :=
    Finset.measurable_prod _ fun i _ => hmt.comp (measurable_pi_apply i)
  have hd₀pos (Z : Config N) : 0 < d₀ Z :=
    Finset.prod_pos fun i _ => hf.pos hN 0 h0 (Z i)
  have hratio (Z : Config N) :
      Real.exp (-pathLogRatio S f (f 0) t Z) = dₜ (S t Z) / d₀ Z := by
    rw [pathLogRatio, Finset.sum_sub_distrib, neg_sub, Real.exp_sub, Real.exp_sum, Real.exp_sum]
    simp only [Real.exp_log (hf.pos hN t ht _), Real.exp_log (hf.pos hN 0 h0 _), d₀, dₜ,
      productDensity]
  have hw : Measurable w := by
    have he : w = fun Z => ENNReal.ofReal (dₜ (S t Z) / d₀ Z) := by
      funext Z
      exact congrArg ENNReal.ofReal (hratio Z)
    rw [he]
    exact ENNReal.measurable_ofReal.comp ((hdₜ.comp (hS.measurable t)).div hd₀)
  have hmul : (fun Z => ENNReal.ofReal (d₀ Z)) * w =
      fun Z => ENNReal.ofReal (dₜ (S t Z)) := by
    funext Z
    change ENNReal.ofReal (d₀ Z) * ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t Z)) = _
    rw [← ENNReal.ofReal_mul (hd₀pos Z).le, hratio, mul_comm (d₀ Z), div_mul_cancel₀ _ (hd₀pos Z).ne']
  change (((initialProductLaw (f 0) N).withDensity w).map (S t)) = productLaw f t N
  have hmeas : Measurable (fun Z => ENNReal.ofReal (d₀ Z)) :=
    ENNReal.measurable_ofReal.comp hd₀
  rw [initialProductLaw_eq_withDensity_productDensity hm0 (fun z => (hf.pos hN 0 h0 z).le),
    ← withDensity_mul _ hmeas hw, hmul,
    productLaw_eq_withDensity_productDensity hmt (fun z => (hf.pos hN t ht z).le)]
  have hvol := hS.volume_preserving_global t
  ext1 A hA
  rw [Measure.map_apply hvol.measurable hA, withDensity_apply _ (hvol.measurable hA),
    withDensity_apply _ hA]
  exact hvol.setLIntegral_comp_preimage hA (ENNReal.measurable_ofReal.comp hdₜ)

/-- The two particle-law comparisons follow by applying the likelihood bounds
to the event pulled back along the flow. -/
theorem zsb_likelihood_particle {α T : ℝ} {f : ℝ → Phase → ℝ}
    {N : ℕ} (hf : ZsbRow T f N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {A : Set (Config N)} (hA : MeasurableSet A)
    {K : ℝ} (hK : 0 < K) :
    let μ := initialProductLaw (f 0) N
    let u := pathLogRatio S f (f 0) t
    let p := (particleLaw S (f 0) t).real A
    let q := (productLaw f t N).real A
    q ≤ K*p + (1 - ∫ z, min (Real.exp (-u z)) K ∂μ) ∧
      p ≤ K*q + (1 - ∫ z, min (K * Real.exp (-u z)) 1 ∂μ) := by
  intro μ u p q
  let ν := μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-u z)))
  let _ : IsProbabilityMeasure μ := hf.initial
  let _ : IsProbabilityMeasure (productLaw f t N) :=
    isProbabilityMeasure_productLaw (zer_oneParticle_isProb _ (hf.prob t ht))
  have hmap : ν.map (S t) = productLaw f t N := zsb_likelihood_law hf hS ht
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have h := congrArg (fun M : Measure (Config N) => M univ) hmap
    rwa [Measure.map_apply (hS.measurable t) MeasurableSet.univ, preimage_univ,
      (measure_univ : productLaw f t N univ = 1)] at h
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hmf₀ := hf.meas 0 h0
  have hmft := hf.meas t ht
  have hu : Measurable u := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    have hi : Measurable (fun Z => S t Z i) :=
      (measurable_pi_apply i).comp (hS.measurable t)
    exact (Real.measurable_log.comp (hmf₀.comp (measurable_pi_apply i))).sub
      (Real.measurable_log.comp (hmft.comp hi))
  let B := S t ⁻¹' A
  have hB : MeasurableSet B := hS.measurable t hA
  have hp : μ.real B = p :=
    (map_measureReal_apply_of_aemeasurable (hS.measurable t).aemeasurable hA).symm
  have hq : ν.real B = q := by
    rw [← map_measureReal_apply_of_aemeasurable (hS.measurable t).aemeasurable hA, hmap]
  have h := varSup_likelihood_ineq hu.aemeasurable hprob hB hK
  change ν.real B ≤ K*μ.real B + (1 - ∫ z, min (Real.exp (-u z)) K ∂μ) ∧
    μ.real B ≤ K*ν.real B + (1 - ∫ z, min (K * Real.exp (-u z)) 1 ∂μ) at h
  rwa [hp, hq] at h

/-- Only weak convergence of the likelihood paths and the specified
one-time Gaussian marginal laws are needed. -/
theorem zsb_likelihood_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ} (hf : ∀ n, ZsbRow T (F n) n)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T, HasSpectralResolution (A_t D.Ufam t))
    (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin 0 → ℝ) × ℝ))
    (Y : W.Ω → C(processTimeInterval T, (Fin 0 → ℝ) × ℝ))
    (hx : ∀ n z, IsCollisionFree z → ∀ t : processTimeInterval T,
      (X n z t).2 = pathLogRatio (S n) (F n) (F n 0) t z)
    (hy : letI := W.mΩ
      ∀ t : processTimeInterval T, ∀ᵐ z ∂W.μ,
      (Y z t).2 = 1/2 * secondChaos
        (res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2)) W.W W.μ z +
        m (A_t D.Ufam t))
    (h : letI := W.mΩ
      letI := W.prob
      letI : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
        fun n => (hf n).initial
      TendstoInDistribution X atTop Y (fun n => initialProductLaw (F n 0) n) W.μ)
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ processTimeInterval T)
    (A : (n : ℕ) → Set (Config n)) (hA : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n => (particleLaw (S n) (F n 0) (t n)).real (A n)) atTop (𝓝 0) ↔
    Tendsto (fun n => (productLaw (F n) (t n) n).real (A n)) atTop (𝓝 0) := by
  let := W.mΩ
  let := W.prob
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => (hf n).initial
  refine varSup_likelihood_conclude h (fun n => ⟨t n, ht n⟩) _ _
    (fun n => measureReal_nonneg) (fun n => measureReal_nonneg) ?_ ?_
  · intro n K hK
    have hz : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [(hf n).hT]⟩
    have hfin := (hf n).meas 0 hz
    have hfree : ∀ᵐ Z ∂initialProductLaw (F n 0) n, IsCollisionFree Z := by
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
      intro Z hZ
      by_contra hn
      exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hn)
    have he (g : ℝ → ℝ) :
        (∫ z, g ((X n z ⟨t n, ht n⟩).2) ∂initialProductLaw (F n 0) n) =
        ∫ z, g (pathLogRatio (S n) (F n) (F n 0) (t n) z) ∂initialProductLaw (F n 0) n := by
      exact integral_congr_ae (hfree.mono fun z hz => congrArg g (hx n z hz _))
    rw [he (fun x => min (Real.exp (-x)) K), he (fun x => min (K * Real.exp (-x)) 1)]
    exact zsb_likelihood_particle (hf n) (hS n)
      (mem_profileTimeInterval_of_mem_processTimeInterval (ht n)) (hA n) hK
  · intro a ε hε
    obtain ⟨K,hK,hcut⟩ := (varSup_laplace_limit W.isonormal
      (res a (mem_profileTimeInterval_of_mem_processTimeInterval a.2))).2 ε hε
    refine ⟨K,hK,hcut.trans_eq (integral_congr_ae ?_)⟩
    filter_upwards [hy a] with z hz
    simp only [hz, neg_add, neg_mul, sub_eq_add_neg]


#print axioms ZsbRow.initial
#print axioms zsb_likelihood_law
#print axioms zsb_likelihood_particle
#print axioms zsb_likelihood_contiguity

end RieszChaos.ProofsB
