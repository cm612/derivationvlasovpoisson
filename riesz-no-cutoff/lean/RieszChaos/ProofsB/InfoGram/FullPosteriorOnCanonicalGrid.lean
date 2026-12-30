module

public import RieszChaos.ProofsB.InfoGram.FixedFullBlockCertificate
public import RieszChaos.ProofsB.Dense.CanonicalBlockMeasurable
public import RieszChaos.ProofsB.Dense.CanonicalDatum

/-! # Bridge the uniform physical grid to the full posterior integral -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology ENNReal

set_option maxHeartbeats 1300000 in
theorem fixed_full_posterior_on_grid {A R T : ℝ} (hA : 0≤A) (hT : 0<T)
    {u : CbSmoothProfile} {V : Set CbSmoothProfile}
    (G : DenseLocalGridConstruction A R u V id (fun _=>1) 31)
    (X : CbSmoothProfile→FixedDatumRaw)
    (hData : ∀ v∈profileOA A,IsSmoothFixedDatum T (X v))
    (hInit : ∀ v∈profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v)
    (B : DenseCommonFrameBounds A T X)
    (j N : ℕ) (hN : 2≤N) {t c C Cstar K L : ℝ}
    (ht : t∈fixedTimeInterval T) (hc : 0<c) (hCs : 0≤Cstar) (hK : 0≤K) (hL : 0≤L)
    (hCard : (Fintype.card {z // z∈tbCentres R (G.m j)}:ℝ) ≤ K*(G.m j:ℝ)^6)
    (hBudget : ((K*(2*Cstar^2))*(G.m j:ℝ)^24/N)^2 ≤ min ((c/2)^2) (L/4)) :
    let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (G.m j)}
    let Y (p : DenseGridParams R G.m) := denseCanonicalDatum (X (u+G.perturb p))
    (∀ bg : (l : {l : ℕ // l≠j})→ParameterSpace (ell l.1),
      let P := denseCanonicalBlockLaw j .pure Y bg
      FisherSpectralBounds P (G.a j) (G.s j) t c C ∧
      ∀ η∈doubledParameterBox (G.a j) (ell j),L≤posteriorPositivePartHSSq P (G.a j) (G.s j) (G.s j) t η) →
    (∀ bg : (l : {l : ℕ // l≠j})→ParameterSpace (ell l.1),∀ choice : FixedQChoice,
      PosteriorDerivativeBounds (denseCanonicalBlockLaw j choice Y bg) (G.a j) N t (G.m j) Cstar) →
    ∀ p : DenseGridParams R G.m,∀ choice : FixedQChoice,
      let D := varSupActive (fun p=>fixedDatumProfile (Y p) 0)
        (fun n i s p=>fixedQ i (fixedDatumProfile (Y p)) n s) choice j p
      FisherSpectralBounds D (G.a j) N t (c/2) (C+c/2) ∧
      PosteriorDerivativeBounds D (G.a j) N t (G.m j) Cstar ∧ PosteriorDensityAssumptions D (G.a j) N t ∧
      ∀ η∈doubledParameterBox (G.a j) (ell j),L/4≤posteriorFullHSSq D (G.a j) N t η := by
  intro ell Y hRef hDer p choice D
  let bg (l : {l : ℕ // l≠j}) := p l.1
  let f (η : ParameterSpace (ell j)) := fixedDatumProfile (Y (infoGram_patch_block j (bg,η)))
  let f₀ (η : ParameterSpace (ell j)) := f η 0
  have he (η : ParameterSpace (ell j)) : infoGram_patch_block j (bg,η)=Function.update p j η := by
    funext l
    by_cases hl : l=j
    · subst l; simp [infoGram_patch_block]
    · simp [infoGram_patch_block,Function.update_of_ne hl,bg,hl]
  have hY (η : ParameterSpace (ell j)) : IsSmoothFixedDatum T (Y (infoGram_patch_block j (bg,η))) :=
    dense_canonical_datum_smooth (hData _ (G.stays _ (G.perturb_mem _)))
  have hDen (i : FixedQChoice) : PosteriorDensityAssumptions (denseCanonicalBlockLaw j i Y bg) (G.a j) N t := by
    obtain ⟨hp,hq⟩ := dense_canonical_block_positive_density (a:=G.a j) j N hN i Y bg ht (fun η _=>hY η)
    obtain ⟨hm₀,hmt⟩ := dense_canonical_block_measurable G hA hT.le X hData hInit B j N ht i bg
    exact ⟨hp,hq,hm₀,hmt,infoGram_active_fisher_integrable (G.apos j) _ hm₀ (hDer bg i).1 hp,
      infoGram_active_fisher_integrable (G.apos j) _ hmt (hDer bg i).2 hq⟩
  have hP := hRef bg
  have h := fixed_full_block_certificate (G.apos j) hN
    (show 0<G.s j from zero_lt_two.trans_le (G.population j).1) hK hCs hc hL hCard hBudget f₀ f
    hP.1 hP.2 (hDer bg) hDen choice
  have hEq : D=denseCanonicalBlockLaw j choice Y bg := by
    congr 1
  exact hEq ▸ h

end RieszChaos.ProofsB
