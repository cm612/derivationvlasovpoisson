module

public import RieszChaos.ProofsB.Dense.CanonicalBlockMeasurable
public import RieszChaos.ProofsB.Dense.ProfileTransfer
public import RieszChaos.ProofsB.InfoGram.ActiveDerivativeTransfer

/-! # Transfer the actual nonlinear active family to every compatible datum -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- A constructed smooth parameter family and the supplied datum have
the same density on the entire physical strip and the entire doubled
box. The initial and time derivative estimates transfer as stated. -/
theorem dense_canonical_active_transfer {A R T : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    {X : CbSmoothProfile→FixedDatumRaw}
    (hData : ∀ v∈profileOA A,IsSmoothFixedDatum T (X v))
    (hInit : ∀ v∈profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v)
    (j : ℕ) (ω : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z // z∈tbCentres R (G.m l.1)}))
    (f : ParameterSpace (Fintype.card {z // z∈tbCentres R (G.m j)})→ℝ→Phase→ℝ)
    (φ : ParameterSpace (Fintype.card {z // z∈tbCentres R (G.m j)})→ℝ→ℝ→Phase→Phase)
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) :
    let ell := Fintype.card {z // z∈tbCentres R (G.m j)}
    let Y (η : ParameterSpace ell) := u+G.perturb (infoGram_patch_block j (ω,η))
    (∀ η∈doubledParameterBox (G.a j) ell,
      IsFixedClassicalVlasovOn 2 T (f η) ∧ DenseShortFrame 2 T (f η) (φ η) ∧
      (∀ t∈fixedTimeInterval T,∀ z,f η t z=normalizedExpDensity (Y η) (φ η 0 t z)) ∧
      (∀ t∈fixedTimeInterval T,∀ z,0 < f η t z) ∧
      (∀ t∈fixedTimeInterval T,∫ z,f η t z=1) ∧
      (∀ t∈fixedTimeInterval T,∀ x,|spatialDensity (f η) t x| ≤ B) ∧
      (∀ t∈fixedTimeInterval T,∀ x,‖rieszField 2 (f η) t x‖ ≤ E)) →
    (∀ η∈doubledParameterBox (G.a j) ell,∀ t∈fixedTimeInterval T,f η t=fixedDatumProfile (X (Y η)) t) ∧
    ∀ N : ℕ,∀ t∈fixedTimeInterval T,∀ (Cstar : ℝ) (choice : FixedQChoice),
      PosteriorDerivativeBounds
        ⟨fun η=>f η 0,fun N t η=>fixedQ choice (f η) N t⟩ (G.a j) N t (G.m j) Cstar →
      PosteriorDerivativeBounds
        (denseCanonicalBlockLaw j choice (fun p=>denseCanonicalDatum (X (u+G.perturb p))) ω)
        (G.a j) N t (G.m j) Cstar := by
  intro ell Y h
  have hAll (η : ParameterSpace ell) (hη : η∈doubledParameterBox (G.a j) ell) :
      ∀ t∈fixedTimeInterval T,f η t=fixedDatumProfile (X (Y η)) t := by
    have hY : Y η∈profileOA A := G.stays _ (G.perturb_mem _)
    obtain ⟨hc,hφ,ht,hpos,hm,hρ,hE'⟩ := h η hη
    exact dense_profile_agrees (hData _ hY) hY (hInit _ hY) hc hφ ht hpos hm hB hE hρ hE'
  refine ⟨hAll,?_⟩
  intro N t ht Cstar choice hD
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,ht.1.trans ht.2⟩
  let P := denseCanonicalBlockLaw j choice (fun p=>denseCanonicalDatum (X (u+G.perturb p))) ω
  have he₀ : ∀ η∈doubledParameterBox (G.a j) ell,P.f0 η=f η 0 :=
    fun η hη=>(hAll η hη 0 h0).symm
  have he₁ : ∀ η∈doubledParameterBox (G.a j) ell,P.qt N t η=fixedQ choice (f η) N t := by
    intro η hη
    have he := hAll η hη t ht
    cases choice <;> funext z
    · exact congrFun he.symm z
    · change (1-(N:ℝ)⁻¹)*fixedDatumProfile (X (Y η)) t z+(N:ℝ)⁻¹*fixedW z =
        (1-(N:ℝ)⁻¹)*f η t z+(N:ℝ)⁻¹*fixedW z
      rw [he]
  exact ⟨(infoGram_active_derivative_transfer P.f0 _ he₀ hD.1).1,
    (infoGram_active_derivative_transfer (P.qt N t) _ he₁ hD.2).1⟩

end RieszChaos.ProofsB
