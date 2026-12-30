module
public import RieszChaos.ProofsB.InfoData.VariantPosteriorTransport
public import RieszChaos.ProofsB.InfoData.VariantPosteriorAffinity
public import RieszChaos.ProofsB.InfoGram.ProductBlocks

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- All analytic hypotheses on one active block. The matrices are the
actual Fisher matrices of the actual reference, not surrogates; the
conditional theorem below uses the common product law for all N. -/
structure W1VariantBlockCertificate {ell : ℕ → ℕ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ}
    (j m M N : ℕ) (a T t c C Cstar I : ℝ) (choice : FixedQChoice)
    (x : (∀ k,ParameterSpace (ell k)) → VariantDatumRaw)
    (μ : Measure ((k : {k : ℕ // k≠j}) → ParameterSpace (ell k.1))) where
  D : ((k : {k : ℕ // k≠j}) → ParameterSpace (ell k.1)) → ParameterizedLaw (ell j)
  S : ((k : {k : ℕ // k≠j}) → ParameterSpace (ell k.1)) → ℝ → Config N → Config N
  identify : ∀ᵐ ω ∂μ,∀ᵐ η ∂uniformParameterMeasure a (ell j),
    let X := x (infoGram_patch_block j (ω,η))
    IsFiniteVariantDatum M T α ρ χ X ∧
    w1_variantFlowMod (ρ N) (variantDatumFlows X N)=S ω ∧
    (D ω).f0 η=variantDatumProfile X N 0 ∧
    (D ω).qt N t η=fixedQ choice (variantDatumProfile X N) N t
  analytic : ∀ᵐ ω ∂μ,PosteriorDerivativeBounds (D ω) a N t m Cstar ∧
    PosteriorDensityAssumptions (D ω) a N t ∧ W1PosteriorMeasureFlow (S ω) ∧
    FisherSpectralBounds (D ω) a N t c C ∧
    ∀ η∈doubledParameterBox a (ell j),I ≤ posteriorFullHSSq (D ω) a N t η

/-- Exact averaging step from the actual variant information gap,
using the general volume-preserving posterior theorem. -/
theorem w1_variant_posterior_product (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ b : ℝ,0 < b ∧ ∀ Cstar : ℝ,0 < Cstar → ∃ (e : ℕ → ℝ),(∀ N,0 ≤ e N) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ (ell : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j,0 < a j)
      (α ρ : ℕ → ℝ) (χ : ℝ → ℝ) (j m M N : ℕ) {T t : ℝ}
      (ht : t∈fixedTimeInterval T) (ht0 : 0 < t) (choice : FixedQChoice) (I : ℝ)
      (x : (∀ k,ParameterSpace (ell k)) → VariantDatumRaw),
      2 ≤ N → 2 ≤ m → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) → (ell j:ℝ) ≤ C*(m:ℝ)^6 → (N:ℝ)^(-(1:ℝ)/100) ≤ a j → Measurable (fun p=>variantDatumAffinity (x p) N choice t) → W1VariantBlockCertificate (α:=α) (ρ:=ρ) (χ:=χ) j m M N (a j) T t c C Cstar I choice x
        (Measure.infinitePi fun k : {k : ℕ // k≠j}=>uniformParameterMeasure (a k.1) (ell k.1)) → (∫⁻ p,ENNReal.ofReal (variantDatumAffinity (x p) N choice t)
        ∂(Measure.infinitePi fun k=>uniformParameterMeasure (a k) (ell k))) ≤ ENNReal.ofReal ((1+e N)*Real.exp (-b*I)) := by
  obtain ⟨b,hb,H⟩ := w1_transport_posterior c C hc hC
  refine ⟨b,hb,?_⟩
  intro Cstar hCs
  obtain ⟨e,he,hlim,HE⟩ := H Cstar hCs
  refine ⟨e,he,hlim,?_⟩
  intro ell a ha α ρ χ j m M N T t ht ht0 choice I x hN hm hmN hell hwidth hMeas cert
  classical
  letI (k : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (a k) (ell k)) :=
    isProbabilityMeasure_uniformParameterMeasure (ha k)
  letI (k : {k : ℕ // k≠j}) : IsProbabilityMeasure (uniformParameterMeasure (a k.1) (ell k.1)) :=
    isProbabilityMeasure_uniformParameterMeasure (ha k.1)
  let μ := Measure.infinitePi (fun k : {k : ℕ // k≠j}=>uniformParameterMeasure (a k.1) (ell k.1))
  let X := fun ω η=>x (infoGram_patch_block (X:=fun k=>ParameterSpace (ell k)) j (ω,η))
  have hp := infoGram_patch_block_preserving (fun k : ℕ=>uniformParameterMeasure (a k) (ell k)) j
  have hMeas' := (ENNReal.measurable_ofReal.comp hMeas).comp hp.measurable
  have hmap := lintegral_map (μ:=μ.prod (uniformParameterMeasure (a j) (ell j)))
    (ENNReal.measurable_ofReal.comp hMeas) hp.measurable
  rw [hp.map_eq] at hmap
  simp only [Function.comp_apply] at hmap hMeas'
  change Measurable (fun q=>ENNReal.ofReal (variantDatumAffinity (x (infoGram_patch_block j q)) N choice t)) at hMeas'
  rw [hmap,lintegral_prod _ hMeas'.aemeasurable]
  rw [←show (∫⁻ _ : (∀ k : {k : ℕ // k≠j},ParameterSpace (ell k.1)),
      ENNReal.ofReal ((1+e N)*Real.exp (-b*I)) ∂μ)=ENNReal.ofReal ((1+e N)*Real.exp (-b*I)) by simp]
  apply lintegral_mono_ae
  filter_upwards [cert.identify,cert.analytic] with ω hω hD
  obtain ⟨hder,hden,hflow,hspec,hgap⟩ := hD
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP : (1/2:ℝ) ≤ posteriorP N N := by unfold posteriorP; rw [div_self hNpos.ne']; norm_num
  have hI : I ≤ posteriorFullInfExponent (cert.D ω) (a j) N t := by
    unfold posteriorFullInfExponent infOverDoubledBox
    apply le_csInf ((show (doubledParameterBox (a j) (ell j)).Nonempty from
      ⟨0,zero_mem_doubledParameterBox (ha j).le⟩).image _)
    rintro _ ⟨η,hη,rfl⟩
    exact hgap η hη
  have Hpost := (HE N m (ell j) N (a j) t (cert.D ω) (cert.S ω) le_rfl hm hmN hell hwidth ht0 hP
    hspec hder hden hflow).2 rfl
  refine le_trans (b:=posteriorAveragedAffinity (le_refl N) (cert.S ω) (cert.D ω) (a j) t) ?_ ?_
  · unfold posteriorAveragedAffinity
    apply lintegral_mono_ae
    filter_upwards [hω] with η hη
    obtain ⟨hx,hS,h₀,hq⟩ := hη
    have HH := w1_variant_posterior_affinity hx hN ht choice (cert.D ω) η h₀ hq
    rw [hS] at HH
    rw [←HH]
    exact ENNReal.ofReal_toReal_le
  · exact Hpost.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hI (neg_nonpos.mpr hb.le))) (by linarith [he N])))

end RieszChaos.ProofsB
