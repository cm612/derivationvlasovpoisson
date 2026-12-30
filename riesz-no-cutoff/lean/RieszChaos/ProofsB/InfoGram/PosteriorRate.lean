module

public import RieszChaos.ProofsB.InfoGram.PosteriorProduct
public import RieszChaos.ProofsB.InfoGram.AverageRates

/-! # Convert admissible active-block information into a global rate -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

/-- Data needed at a single observation count, before the choice of the
reference or observation time. Only the analytic block (not its posterior
mean) is assumed. -/
structure InfoGramAdmissibleBlock
    (ell : ℕ → ℕ) (a : ℕ → ℝ) (M N : ℕ) (c C cI K CM L Cstar T R : ℝ)
    (x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw) where
  j : ℕ
  m : ℕ
  hm : 2 ≤ m
  mesh : (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000)
  dim : (ell j:ℝ) ≤ K*(m:ℝ)^6
  dim' : (ell j:ℝ) ≤ (C+c/2)*(m:ℝ)^6
  width : (N:ℝ)^(-(1:ℝ)/100) ≤ a j
  log_lower : R ≤ Real.log m
  time_lower : ((Real.log m)^2)⁻¹ ≤ T/2
  cert : ∀ choice : FixedQChoice, ∀ t ∈ fixedMidTimeInterval T,
    InfoGramBlockCertificate j m M N (a j) T t c C cI CM L Cstar choice x
      (Measure.infinitePi fun k : {k : ℕ // k ≠ j} => uniformParameterMeasure (a k.1) (ell k.1))

/-- The output is the mid-interval mean from eq:average with uniform
prefactor 2. The rate function may be log N or the smaller fixedLN N. -/
theorem infoGram_mid_posterior_rate
    (c C cI K : ℝ) (hc : 0<c) (hC : 0<C) (hcI : 0<cI) (hK : 0≤K) :
    ∃ b : ℝ, 0<b ∧
      ∀ (CM L Cstar T ε d : ℝ), 0≤CM → 0<L → 0<Cstar → 0<T → 0≤ε →
        d ≤ b*L^2*(T/2)*ε →
      ∀ (ell : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0<a j) (M : ℕ)
        (r : ℕ → ℝ) (hr : ∀ N, 0≤r N)
        (x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw),
        (∀ N choice t, Measurable (fun p => fixedAffinity N choice (fixedDatumFlows (x p) N)
          (fixedDatumProfile (x p)) t)) →
        (∀ᶠ N in atTop, Nonempty (InfoGramAdmissibleBlock ell a M N c C cI K CM L Cstar T (ε*r N) x)) →
        ∀ᶠ N in atTop, ∀ choice : FixedQChoice, ∀ t ∈ fixedMidTimeInterval T,
          (∫⁻ p, ENNReal.ofReal (fixedAffinity N choice (fixedDatumFlows (x p) N)
            (fixedDatumProfile (x p)) t) ∂(Measure.infinitePi fun k =>
              uniformParameterMeasure (a k) (ell k))) ≤ ENNReal.ofReal (2*Real.exp (-(d*r N))) := by
  obtain ⟨b,hb,H⟩ := infoGram_posterior_product c C cI K hc hC hcI hK
  refine ⟨b,hb,?_⟩
  intro CM L Cstar T ε d hCM hL hCs hT hε hd ell a ha M r hr x hMeas hB
  obtain ⟨ρ,n,hρ,hlim,hProp⟩ := H CM L Cstar hCM hL hCs
  have hsmall := hlim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hB,hsmall,eventually_ge_atTop n] with N hN hρ₀ hn choice t ht
  obtain ⟨B⟩ := hN
  have ht' := fixedMidTimeInterval_subset_timeInterval hT.le ht
  have H := hProp ell a ha B.j B.m M N ht' choice x hn B.hm B.mesh B.dim B.dim' B.width
    (B.time_lower.trans ht.1) (hMeas N choice t) (B.cert choice t ht)
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm : 0 < (B.m:ℝ) := by exact_mod_cast (show 0<B.m from zero_lt_two.trans_le B.hm)
  rw [Real.rpow_def_of_pos hm,show Real.log (B.m:ℝ) * -(b*L^2*t) = -(b*L^2*t*Real.log (B.m:ℝ)) by ring]
  exact mul_le_mul (by linarith only [hρ₀])
    (infoGram_posterior_rate b L t (T/2) ε (r N) d B.m hb.le (by positivity) ht.1 hε
      (hr N) B.log_lower hd) (Real.exp_pos _).le (by norm_num)

end RieszChaos
