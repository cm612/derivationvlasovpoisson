module
public import RieszChaos.ProofsB.InfoData.VariantInformationDatum
public import RieszChaos.ProofsB.InfoData.VariantActualPureCertificate
public import RieszChaos.ProofsB.InfoData.VariantActualFrobenius
public import RieszChaos.ProofsB.InfoData.VariantSelectedActive
public import RieszChaos.ProofsB.InfoGram.ActiveInitialScore
public import RieszChaos.ProofsB.InfoData.VariantPosteriorLocal

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff Metric
open scoped NNReal ContDiff

/-- A packaged local active description of the true nonlinear family.
All its inputs are the checked uniform perturbation theorem; the
analytic information estimate is not part of the package. -/
structure W1VariantActiveFamily (M ell m : ℕ) (a T L R K U A c K_L τ : ℝ)
    (W : ℕ→ℕ→ℝ) (α ρ : ℕ→ℝ) (χ : ℝ→ℝ)
    (B : Phase→ℝ) (h : Fin ell→Phase→ℝ) where
  x : ParameterSpace ell→VariantDatumRaw
  Φ : ℕ→ParameterSpace ell→ℝ→ℝ→Phase→Phase
  initial : ∀ η∈doubledParameterBox a ell,variantDatumInitial (x η)=w1PerturbDatum L B h η
  valid : ∀ η∈doubledParameterBox a ell,IsFiniteVariantDatum M T α ρ χ (x η)
  flow : ∀ N≥2,∀ η∈doubledParameterBox a ell,IsTimeDepFlow
      (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ (variantDatumProfile (x η) N))) (Φ N η)
  tr : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,
      variantDatumProfile (x η) N t z=w1PerturbDatum L B h η (Φ N η 0 t z)
  field : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ t x',
      ‖variantRieszField (α N) (ρ N) χ (variantDatumProfile (x η) N) t x'‖≤R
  lip : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ t,
      LipschitzWith (K*L).toNNReal (variantRieszField (α N) (ρ N) χ (variantDatumProfile (x η) N) t)
  osc : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,
      ‖velocityScore (variantDatumProfile (x η) N) t z-(L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)‖≤U*(1+τ*L)
  cap : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,
      ‖variantDatumProfile (x η) N t z‖≤A*w1PhaseWeight z
  dec : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ j≤M,∀ k t z,
      japaneseBracket z^k*‖iteratedFDeriv ℝ j (variantDatumProfile (x η) N t) z‖≤W j k
  low : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,
      ‖z‖≤2*(5+R)+5→c≤variantDatumProfile (x η) N t z
  low0 : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ z,
      ‖z‖≤2*(5+R)+7→c≤variantDatumProfile (x η) N 0 z
  push : ∀ N≥2,∀ η∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,
      MeasurePreserving (Φ N η t 0) (vlasovMeasure (variantDatumProfile (x η) N) 0) (vlasovMeasure (variantDatumProfile (x η) N) t)
  flowc : ∀ N≥2,∀ η∈doubledParameterBox a ell,Continuous (fun p : ℝ×Phase=>Φ N η p.1 0 p.2)
  scorec : ∀ N≥2,∀ η∈doubledParameterBox a ell,Continuous (fun p : ℝ×Phase=>velocityScore (variantDatumProfile (x η) N) p.1 p.2)
  fieldc : ∀ N≥2,∀ η∈doubledParameterBox a ell,Continuous (fun p : ℝ×Pos=>variantRieszField (α N) (ρ N) χ (variantDatumProfile (x η) N) p.1 p.2)
  jets : ∀ N≥2,∀ t∈fixedTimeInterval T,W1ParameterLogJets (fun η=>variantDatumProfile (x η) N t) a (K_L*(m:ℝ)^9)

theorem w1_variant_active_families (M : ℕ) (hM : 6≤M) (C : ℕ→ℝ) (ε : ℝ) (hε : 0<ε) :
    ∃ τ R K U A c : ℝ,0<τ ∧ 0≤R ∧ 0≤K ∧ 0≤U ∧ U*τ≤ε ∧ 0≤A ∧ 0<c ∧
    ∀ L : ℝ,1≤L→∃ K_L : ℝ,1≤K_L ∧ ∃ W : ℕ→ℕ→ℝ,(∀ j k,0≤W j k) ∧
    ∀ (α ρ : ℕ→ℝ) (χ : ℝ→ℝ),VariantTailCutoff χ→
      (∀ N≥2,1<α N ∧ α N≤2)→(∀ N≥2,0≤ρ N)→
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      Nonempty (W1VariantActiveFamily M ell m a (τ/L) L R K U A c K_L τ W α ρ χ B h) := by
  obtain ⟨τ,R,K,U,A,c,hτ,hR,hK,hU,hUτ,hA,hc,H⟩ := w1_variant_information_datum M hM C ε hε
  refine ⟨τ,R,K,U,A,c,hτ,hR,hK,hU,hUτ,hA,hc,?_⟩
  intro L hL
  obtain ⟨K_L,hKL,W,hW,H'⟩ := H L hL
  refine ⟨K_L,hKL,W,hW,?_⟩
  intro α ρ χ hχ hα hρ m ell a B h Hinput
  obtain ⟨x,Φ,hdata,hcore,hJ⟩ := H' α ρ χ hχ hα hρ m ell a B h Hinput
  refine ⟨⟨x,Φ,fun η hη=>(hdata η hη).1,fun η hη=>(hdata η hη).2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hJ⟩⟩
  all_goals
    intro N hN η hη
    obtain ⟨hφ,htr,hE,hLip,hO,hA,hD,hl,hl0,hP,hφc,hSc,hEc⟩ := hcore N hN η hη
    first | exact hφ | exact htr | exact hE | exact hLip | exact hO | exact hA | exact hD | exact hl | exact hl0 | exact hP | exact hφc | exact hSc | exact hEc

end RieszChaos.ProofsB
