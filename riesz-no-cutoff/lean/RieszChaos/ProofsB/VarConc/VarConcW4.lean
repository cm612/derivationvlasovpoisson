module

public import RieszChaos.ProofsB.VarConc.VarConcW4a

/-! # W4: weak chaos from the concentration criterion

The conclusion of `concentration_criterion` (given as the hypothesis `hcrit`) implies the
uniform convergence of the fixed marginals of the particle law to the product law. The proof is
by contradiction along a convergent sequence of times, with W1 (products), W2 (Lévy) and W3
(continuity in time). -/

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction

namespace RieszChaos

open RieszChaos.ProofsB

/-- Weak chaos of the marginals of the particle law, uniformly in time, from the
concentration criterion. -/
theorem concw_of_criterion {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (hc : ConcCondition T f S)
    (hcrit : ∀ φ : Phase →ᵇ ℝ, ‖φ‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, (particleLaw (S N) (f 0) t).real
        {Z | δ < |concMean φ Z - ∫ z, φ z ∂vlasovMeasure f t|} ≤ ε) :
    ∀ (k : ℕ) (Ψ : Config k →ᵇ ℝ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hk : k ≤ N), ∀ t ∈ Icc (0 : ℝ) T,
        |(∫ Z, Ψ Z ∂marginalLaw (S N) (f 0) t k hk) - ∫ Z, Ψ Z ∂productLaw f t k| ≤ ε := by
  intro k Ψ ε hε
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    exact ⟨le_rfl, by linarith [hf.toBaseProfile.hT]⟩
  have hmeas0 : Measurable (f 0) :=
    (hf.toBaseProfile.schwartz.contDiff 0 h0).continuous.measurable
  -- uniform smallness of the empirical fluctuations of each one-particle function
  have hdev : ∀ φ : Phase →ᵇ ℝ, ‖φ‖ ≤ 1 → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T,
        ∫ Z, |concMean φ Z - ∫ z, φ z ∂vlasovMeasure f t| ∂(particleLaw (S N) (f 0) t) ≤ η := by
    intro φ hφ η hη
    filter_upwards [hcrit φ hφ (η / 2) (half_pos hη) (η / 4) (by positivity),
      eventually_ge_atTop 1] with N hN hN1 t ht
    have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.one_pos hN1
    haveI : IsProbabilityMeasure (particleLaw (S N) (f 0) t) :=
      conc_particleLaw_isProb hf (hS N) h0 t
    have h := concw_abs_integral_le (particleLaw (S N) (f 0) t) (c := concMean φ)
      (concw_mean_cont φ) (fun Z => concw_mean_abs_le hNpos hφ Z)
      (concw_vlasov_abs_le hf ht φ hφ) (δ := η / 2) (half_pos hη)
    have h2 := hN t ht
    linarith
  by_contra hneg
  -- the failure of the claim gives infinitely many violations
  have hfreq : ∃ᶠ N : ℕ in atTop, ∃ hk : k ≤ N, ∃ t ∈ Icc (0 : ℝ) T,
      ε < |(∫ Z, Ψ Z ∂marginalLaw (S N) (f 0) t k hk) - ∫ Z, Ψ Z ∂productLaw f t k| :=
    (Filter.not_eventually.1 hneg).mono fun N hN => by
      push_neg at hN
      exact hN
  obtain ⟨θ, hθmono, hθP⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose hkθ tθ htθ hlt using hθP
  obtain ⟨tstar, htstar, φ2, hφ2mono, hlim⟩ := isCompact_Icc.tendsto_subseq htθ
  have hNtend : Tendsto (θ ∘ φ2) atTop atTop := (hθmono.comp hφ2mono).tendsto_atTop
  have hNreal : Tendsto (fun j => ((θ (φ2 j) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNtend
  have htj : ∀ j, tθ (φ2 j) ∈ Icc (0 : ℝ) T := fun j => htθ _
  have hlimW : Tendsto (fun j => tθ (φ2 j)) atTop (𝓝[Icc 0 T] tstar) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall htj⟩
  -- the empirical fluctuations tend to zero along the sequence
  have hEnull : ∀ φ : Phase →ᵇ ℝ, ‖φ‖ ≤ 1 →
      Tendsto (fun j => ∫ Z, |concMean φ Z - ∫ z, φ z ∂vlasovMeasure f (tθ (φ2 j))|
        ∂(particleLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)))) atTop (𝓝 0) := by
    intro φ hφ
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun j => ?_, fun a ha => ?_⟩
    · exact ha.trans_le (integral_nonneg fun Z => abs_nonneg _)
    · filter_upwards [hNtend.eventually (hdev φ hφ (a / 2) (half_pos ha))] with j hj
      exact lt_of_le_of_lt (hj (tθ (φ2 j)) (htj j)) (by linarith)
  -- the one-particle means converge along the sequence
  have hmeanT : ∀ φ : Phase →ᵇ ℝ,
      Tendsto (fun j => ∫ z, φ z ∂vlasovMeasure f (tθ (φ2 j))) atTop
        (𝓝 (∫ z, φ z ∂vlasovMeasure f tstar)) := fun φ =>
    ((concw_vlasov_continuousOn hf φ) tstar htstar).tendsto.comp hlimW
  have hprodT : ∀ φ : Fin k → Phase →ᵇ ℝ,
      Tendsto (fun j => ∏ i, ∫ z, φ i z ∂vlasovMeasure f (tθ (φ2 j))) atTop
        (𝓝 (∏ i, ∫ z, φ i z ∂vlasovMeasure f tstar)) :=
    fun φ => tendsto_finsetProd _ fun i _ => hmeanT (φ i)
  -- the marginal laws along the sequence
  have hμprob : ∀ j, IsProbabilityMeasure
      (marginalLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)) k (hkθ (φ2 j))) := fun j => by
    unfold marginalLaw firstKMarginal
    haveI := conc_particleLaw_isProb hf (hS (θ (φ2 j))) h0 (tθ (φ2 j))
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_iff.2 fun i => measurable_pi_apply _).aemeasurable).2 inferInstance
  have hμprod : ∀ j, IsProbabilityMeasure (productLaw f (tθ (φ2 j)) k) := fun j =>
    conc_productLaw_isProb hf (concw_sub_profile (htj j)) k
  have hνprod : IsProbabilityMeasure (productLaw f tstar k) :=
    conc_productLaw_isProb hf (concw_sub_profile htstar) k
  -- the products of the marginals converge to the product of the means
  have hmarg : ∀ φ : Fin k → Phase →ᵇ ℝ, (∀ i, ‖φ i‖ ≤ 1) →
      Tendsto (fun j => ∫ Z, ∏ i, φ i (Z i) ∂marginalLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j))
        k (hkθ (φ2 j))) atTop (𝓝 (∫ Z, ∏ i, φ i (Z i) ∂productLaw f tstar k)) := by
    intro φ hφ
    rw [concw_product_integral tstar k φ]
    have hcontΨ : Continuous (fun Z : Config k => ∏ i, φ i (Z i)) :=
      continuous_finsetProd _ fun i _ => (φ i).continuous.comp (continuous_apply i)
    have hrw : ∀ j, ∫ Z, ∏ i, φ i (Z i) ∂marginalLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)) k (hkθ (φ2 j))
        = ∫ Z, ∏ i, φ i (Z (Fin.castLE (hkθ (φ2 j)) i)) ∂particleLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)) :=
      fun j => concw_marginal_integral _ _ _ _ (Ψ := fun Z : Config k => ∏ i, φ i (Z i)) hcontΨ
    have hbound : ∀ᶠ j in atTop,
        |(∫ Z, ∏ i, φ i (Z (Fin.castLE (hkθ (φ2 j)) i)) ∂particleLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)))
          - ∏ i, ∫ z, φ i z ∂vlasovMeasure f (tθ (φ2 j))|
        ≤ ∑ i : Fin k, (2 * ((i : ℕ) : ℝ) / ((θ (φ2 j) : ℕ) : ℝ)
          + ∫ Z, |concMean (φ i) Z - ∫ z, φ i z ∂vlasovMeasure f (tθ (φ2 j))|
              ∂(particleLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)))) := by
      filter_upwards [hNtend.eventually_ge_atTop 2] with j hj
      haveI := conc_particleLaw_isProb hf (hS (θ (φ2 j))) h0 (tθ (φ2 j))
      exact concw_fin_bound (Nat.lt_of_lt_of_le two_pos hj)
        (particleLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)))
        (fun σ => conc_particleLaw_perm (hS _) hj hmeas0 _ σ) φ hφ
        (fun i => ∫ z, φ i z ∂vlasovMeasure f (tθ (φ2 j)))
        (fun i => concw_vlasov_abs_le hf (htj j) (φ i) (hφ i)) (hkθ (φ2 j))
    have hB : Tendsto (fun j => ∑ i : Fin k, (2 * ((i : ℕ) : ℝ) / ((θ (φ2 j) : ℕ) : ℝ)
          + ∫ Z, |concMean (φ i) Z - ∫ z, φ i z ∂vlasovMeasure f (tθ (φ2 j))|
              ∂(particleLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j))))) atTop (𝓝 0) := by
      have hsum0 : Tendsto (fun j => ∑ i : Fin k, (2 * ((i : ℕ) : ℝ) / ((θ (φ2 j) : ℕ) : ℝ)
          + ∫ Z, |concMean (φ i) Z - ∫ z, φ i z ∂vlasovMeasure f (tθ (φ2 j))|
              ∂(particleLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j))))) atTop
          (𝓝 (∑ _i : Fin k, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        have h1 : Tendsto (fun j => 2 * ((i : ℕ) : ℝ) / ((θ (φ2 j) : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := 2 * ((i : ℕ) : ℝ))).div_atTop hNreal
        have h2 := h1.add (hEnull (φ i) (hφ i))
        rw [zero_add] at h2
        exact h2
      rwa [Finset.sum_const_zero] at hsum0
    have hD : Tendsto (fun j =>
        (∫ Z, ∏ i, φ i (Z (Fin.castLE (hkθ (φ2 j)) i)) ∂particleLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)))
          - ∏ i, ∫ z, φ i z ∂vlasovMeasure f (tθ (φ2 j))) atTop (𝓝 0) :=
      squeeze_zero_norm' (by
        filter_upwards [hbound] with j hj
        rw [Real.norm_eq_abs]
        exact hj) hB
    have h1 := hD.add (hprodT φ)
    rw [zero_add] at h1
    exact Tendsto.congr (fun j => by rw [hrw j]; ring) h1
  -- the same for the product laws along the sequence
  have hprodlaw : ∀ φ : Fin k → Phase →ᵇ ℝ,
      Tendsto (fun j => ∫ Z, ∏ i, φ i (Z i) ∂productLaw f (tθ (φ2 j)) k) atTop
        (𝓝 (∫ Z, ∏ i, φ i (Z i) ∂productLaw f tstar k)) := by
    intro φ
    simp only [concw_product_integral]
    exact hprodT φ
  -- Lévy's theorem for both sequences, and the contradiction
  haveI hμI : ∀ j, IsProbabilityMeasure
      (marginalLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)) k (hkθ (φ2 j))) := hμprob
  haveI hμP : ∀ j, IsProbabilityMeasure (productLaw f (tθ (φ2 j)) k) := hμprod
  haveI := hνprod
  have hA : Tendsto (fun j => ∫ Z, Ψ Z ∂marginalLaw (S (θ (φ2 j))) (f 0) (tθ (φ2 j)) k (hkθ (φ2 j)))
      atTop (𝓝 (∫ Z, Ψ Z ∂productLaw f tstar k)) :=
    concw_levy hmarg Ψ
  have hB : Tendsto (fun j => ∫ Z, Ψ Z ∂productLaw f (tθ (φ2 j)) k) atTop
      (𝓝 (∫ Z, Ψ Z ∂productLaw f tstar k)) :=
    concw_levy (fun φ _ => hprodlaw φ) Ψ
  have hdiff := hA.sub hB
  rw [sub_self] at hdiff
  have habs := hdiff.abs
  rw [abs_zero] at habs
  have hev := habs.eventually (gt_mem_nhds hε)
  obtain ⟨j, hj1, hj2⟩ :=
    (hev.and (Eventually.of_forall fun j => hlt (φ2 j))).exists
  linarith

end RieszChaos
