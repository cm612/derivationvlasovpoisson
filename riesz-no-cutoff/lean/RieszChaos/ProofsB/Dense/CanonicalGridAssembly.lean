module

public import RieszChaos.ProofsB.Dense.GridCertificateReduction
public import RieszChaos.ProofsB.Dense.CanonicalBlockCertificate
public import RieszChaos.ProofsB.Dense.CanonicalBlockMeasurable
public import RieszChaos.ProofsB.InfoGram.ActiveFisherIntegrable

/-! # Assemble the dense sparse-grid certificate for the canonical laws -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

/-- All outputs refer to one supported sequence, the true canonical
laws, and the original particle counts. The remaining independent
inputs are the pure Fisher estimates, the optional-mixing error,
and the actual parameter derivative bounds. -/
theorem dense_canonical_grid_assembly {A R T : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    (hA : 0 ≤ A) (hT : 0 ≤ T) {X : CbSmoothProfile→FixedDatumRaw} {O : Set ℝ}
    (hO : O⊆fixedTimeInterval T)
    (hData : ∀ v∈profileOA A,IsSmoothFixedDatum T (X v))
    (hInit : ∀ v∈profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v)
    (B : DenseCommonFrameBounds A T X) {c C cI Cstar : ℝ}
    (hc : 0 < c) (hcI : 0 < cI) (hCs : 0 < Cstar) :
    let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (G.m j)}
    let Y (p : DenseGridParams R G.m) := denseCanonicalDatum (X (u+G.perturb p))
    let μ (j : ℕ) := Measure.infinitePi fun l : {l : ℕ // l≠j} =>
      uniformParameterMeasure (G.a l.1) (ell l.1)
    (∀ t∈O∪Ioc (0:ℝ) T,∀ᶠ j in atTop,∀ᵐ ω ∂μ j,
      let P := denseCanonicalBlockLaw j .pure Y ω
      let Q := denseCanonicalBlockLaw j .mixture Y ω
      let L := 4*cI*t*Real.log (G.m j:ℝ)
      FisherSpectralBounds P (G.a j) (G.s j) t c C ∧
      (∀ η∈doubledParameterBox (G.a j) (ell j),
        L ≤ posteriorPositivePartHSSq P (G.a j) (G.s j) (k (G.s j)) t η) ∧
      (∀ η∈doubledParameterBox (G.a j) (ell j),
        matrixHSSq (fisherTime Q (G.a j) (G.s j) t η-fisherTime P (G.a j) (G.s j) t η)
          ≤ min ((c/2)^2) (L/4)) ∧
      (∀ choice : FixedQChoice,PosteriorDerivativeBounds (denseCanonicalBlockLaw j choice Y ω)
        (G.a j) (G.s j) t (G.m j) Cstar)) →
    DenseGridAnalyticInput G T (c/2) (C+c/2) O X := by
  intro ell Y μ hm
  refine ⟨cI,Cstar,hcI,hCs,?_⟩
  intro t ht
  have ht' : t∈fixedTimeInterval T := ht.elim (fun h=>hO h) (fun h=>⟨h.1.le,h.2⟩)
  filter_upwards [hm t ht] with j hj choice
  let L := 4*cI*t*Real.log (G.m j:ℝ)
  have hL : 0 ≤ L := by
    have hlog : 0 ≤ Real.log (G.m j:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ G.m j from
      (by decide : 1≤2).trans (G.hm j)))
    exact mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4*cI) ht'.1) hlog
  have hD (ω : (l : {l : ℕ // l≠j})→ParameterSpace (ell l.1))
      (η : ParameterSpace (ell j)) :
      IsSmoothFixedDatum T (X (u+G.perturb (infoGram_patch_block j (ω,η)))) :=
    hData _ (G.stays _ (G.perturb_mem _))
  have hSupp : ∀ᵐ η ∂uniformParameterMeasure (G.a j) (ell j),
      η∈doubledParameterBox (G.a j) (ell j) := by
    filter_upwards [ae_mem_parameterBox (G.apos j)] with η hη
    intro i
    have h := hη i
    linarith [(G.apos j)]
  have hEq : L/4=cI*t*Real.log (G.m j:ℝ) := by dsimp only [L]; ring
  rw [← hEq]
  refine dense_canonical_block_certificate (ell:=ell) j (G.m j) 6 (G.s j) (k (G.s j))
    (G.population j).1 (G.population j).2.1 ht' hc hL
    (fun p=>X (u+G.perturb p)) (μ j)
    (Filter.Eventually.of_forall fun ω η _=>hD ω η) hSupp
    (hj.mono fun _ h=>⟨h.1,h.2.1⟩) (hj.mono fun _ h=>h.2.2.1) choice ?_
  refine hj.mono fun ω hω=>?_
  let P := denseCanonicalBlockLaw j choice Y ω
  have hd := hω.2.2.2 choice
  obtain ⟨hm₀,hmt⟩ := dense_canonical_block_measurable G hA hT X hData hInit B j (G.s j) ht' choice ω
  obtain ⟨hp₀,hpt⟩ := dense_canonical_block_positive_density j (G.s j) (G.population j).1 choice
    Y ω ht' (fun η _=>dense_canonical_datum_smooth (hD ω η))
  exact ⟨hd,hm₀,hmt,
    infoGram_active_fisher_integrable (G.apos j) P.f0 hm₀ hd.1 hp₀,
    infoGram_active_fisher_integrable (G.apos j) (P.qt (G.s j) t) hmt hd.2 hpt⟩

end RieszChaos.ProofsB
