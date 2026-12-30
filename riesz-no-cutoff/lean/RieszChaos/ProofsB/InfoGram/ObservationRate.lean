module

public import RieszChaos.ProofsB.InfoGram.PosteriorRate

/-! # Posterior averaging along variable observation times -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

structure InfoGramObservationBlock
    (ell : ℕ → ℕ) (a : ℕ → ℝ) (M N : ℕ) (c C cI K CM L Cstar T t R : ℝ)
    (x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw) where
  j : ℕ
  m : ℕ
  hm : 2 ≤ m
  mesh : (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000)
  dim : (ell j:ℝ) ≤ K*(m:ℝ)^6
  dim' : (ell j:ℝ) ≤ (C+c/2)*(m:ℝ)^6
  width : (N:ℝ)^(-(1:ℝ)/100) ≤ a j
  time_lower : ((Real.log m)^2)⁻¹ ≤ t
  log_product : R ≤ t*Real.log m
  cert : ∀ choice : FixedQChoice,
    InfoGramBlockCertificate j m M N (a j) T t c C cI CM L Cstar choice x
      (Measure.infinitePi fun k : {k : ℕ // k ≠ j} => uniformParameterMeasure (a k.1) (ell k.1))

/-- No lower bound on t alone is used beyond the posterior cutoff. This
covers both constant and quadratic information gains in the short-time
argument, with the vanishing relative error retained in the constant case. -/
theorem infoGram_observation_posterior_rate
    (c C cI K : ℝ) (hc : 0<c) (hC : 0<C) (hcI : 0<cI) (hK : 0≤K) :
    ∃ b : ℝ, 0<b ∧ ∀ CM L Cstar T : ℝ, 0≤CM → 0<L → 0<Cstar →
      ∀ (ell : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0<a j) (M : ℕ)
        (s : ℕ→ℕ) (hs : StrictMono s) (τ R : ℕ→ℝ)
        (x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw),
        (∀ j, τ j ∈ fixedTimeInterval T) →
        (∀ j choice, Measurable (fun p=>fixedAffinity (s j) choice (fixedDatumFlows (x p) (s j))
          (fixedDatumProfile (x p)) (τ j))) →
        (∀ᶠ j in atTop, Nonempty (InfoGramObservationBlock ell a M (s j) c C cI K CM L Cstar T (τ j) (R j) x)) →
        ∃ ρ : ℕ → ℝ, (∀ j, 0≤ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧
          ∀ᶠ j in atTop, ∀ choice : FixedQChoice,
            (∫⁻ p, ENNReal.ofReal (fixedAffinity (s j) choice (fixedDatumFlows (x p) (s j))
              (fixedDatumProfile (x p)) (τ j)) ∂(Measure.infinitePi fun k=>
                uniformParameterMeasure (a k) (ell k))) ≤
              ENNReal.ofReal ((1+ρ j)*Real.exp (-(b*L^2*R j))) := by
  obtain ⟨b,hb,H⟩ := infoGram_posterior_product c C cI K hc hC hcI hK
  refine ⟨b,hb,?_⟩
  intro CM L Cstar T hCM hL hCs ell a ha M s hs τ R x htime hMeas hcert
  obtain ⟨ρ,n,hρ,hlim,hProp⟩ := H CM L Cstar hCM hL hCs
  refine ⟨fun j=>ρ (s j),fun j=>hρ _,hlim.comp hs.tendsto_atTop,?_⟩
  filter_upwards [hcert, hs.tendsto_atTop.eventually_ge_atTop n] with j hj hn choice
  obtain ⟨B⟩ := hj
  have h := hProp ell a ha B.j B.m M (s j) (htime j) choice x hn B.hm B.mesh B.dim B.dim'
    B.width B.time_lower (hMeas j choice) (B.cert choice)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm : 0<(B.m:ℝ) := by exact_mod_cast (show 0<B.m from zero_lt_two.trans_le B.hm)
  rw [Real.rpow_def_of_pos hm]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg zero_le_one (hρ _))
  apply Real.exp_le_exp.mpr
  have hi := mul_le_mul_of_nonneg_left B.log_product (show 0≤b*L^2 by positivity)
  nlinarith only [hi,show Real.log (B.m:ℝ)*-(b*L^2*τ j)=-(b*L^2*(τ j*Real.log (B.m:ℝ))) by ring]

end RieszChaos
