module

public import RieszChaos.ProofsB.Dense.CanonicalInitialScore
public import RieszChaos.ProofsB.Dense.CanonicalActiveParameters
public import RieszChaos.ProofsB.InfoGram.ActualCoordinateTimeGram

/-! # Canonical pure initial and time Fisher matrices are the exact uncut Grams -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

set_option maxHeartbeats 900000 in
theorem dense_canonical_active_grams {A R T : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D₀ : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D₀)
    (hA : 0≤A) (hD : 31≤D₀) (hT : 0<T) {X : CbSmoothProfile→FixedDatumRaw}
    (hData : ∀ v∈profileOA A,IsSmoothFixedDatum T (X v))
    (hInit : ∀ v∈profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v)
    (j : ℕ) (ω : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z //z∈tbCentres R (G.m l.1)}))
    {B S Cstar : ℝ} (hB : 0≤B) (hS : 0≤S) (hC : 0≤Cstar) :
    let m := G.m j
    let a := G.a j
    let ell := Fintype.card {z // z∈tbCentres R m}
    let Y (p : DenseGridParams R G.m) := denseCanonicalDatum (X (u+G.perturb p))
    let P := denseCanonicalBlockLaw j .pure Y ω
    let Q (ξ : ParameterSpace ell) := X (u+G.perturb (infoGram_patch_block j (ω,ξ)))
    (∀ s∈fixedTimeInterval T,PosteriorDerivativeBounds P a (G.s j) s m Cstar) →
    (∀ ξ∈doubledParameterBox a ell,∀ s∈softTimeInterval T,∀ z,‖velocityScore (fixedDatumProfile (Q ξ)) s z‖ ≤ B) →
    (∀ ξ∈doubledParameterBox a ell,∀ s∈softTimeInterval T,∀ z w,
      ‖velocityScore (fixedDatumProfile (Q ξ)) s z-velocityScore (fixedDatumProfile (Q ξ)) s w‖ ≤ S*phaseDist z w) →
    ∀ η∈doubledParameterBox a ell,
    let f := fixedDatumProfile (Q η)
    ∀ (U : LinearisedPropagatorData 2 (T-1) f),
    letI := U.finiteMeasure
    SoftVlasovFrameFields T f U.Φ →
    Continuous (fun p : (ℝ×ℝ)×Phase=>U.Φ p.1.1 p.1.2 p.2) →
    let b (i : Fin ell) := infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)
    fisherInitial P a η=(fun i i'=>inner ℝ (b i) (b i')) ∧
    ∀ t∈softTimeInterval T,
      fisherTime P a (G.s j) t η=(fun i i'=>inner ℝ (U.Ufam t 0 (b i)) (U.Ufam t 0 (b i'))) := by
  intro m a ell Y P Q hReg hCap hLip η hη f U
  letI := U.finiteMeasure
  intro H hΦc b
  have hd (ξ : ParameterSpace ell) : IsSmoothFixedDatum T (Q ξ) :=
    hData _ (G.stays _ (G.perturb_mem _))
  have hf := dense_smooth_to_soft (hd η)
  have hScore := dense_canonical_initial_score G hA hD hData hInit j ω η hη
  refine ⟨?_,?_⟩
  · change fisherMatrix (fun ξ=>fixedDatumProfile (Q ξ) 0) a η=_
    exact infoGram_active_initial_gram hf hT _ η rfl hScore
  · intro t ht
    change fisherMatrix (fun ξ=>fixedDatumProfile (Q ξ) t) a η=_
    exact infoGram_actual_coordinate_time_gram hT (G.apos j) hB hS hC Q
      (fun ξ _=>hd ξ) η hη U H hΦc hCap hLip (fun s hs=>(hReg s hs).2) hScore t ht

end RieszChaos.ProofsB
