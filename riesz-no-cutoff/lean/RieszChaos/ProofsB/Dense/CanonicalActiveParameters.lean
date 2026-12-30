module

public import RieszChaos.ProofsB.Dense.CanonicalActiveTransfer
public import RieszChaos.ProofsB.Dense.CommonFrameAnySmaller
public import RieszChaos.ProofsB.InfoData.PerturbCompleteParameters

/-! # The actual nonlinear parameter theorem applies to the supported grid -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff

set_option maxHeartbeats 1500000 in
/-- W1's checked nonlinear parameter jets transfer to the actual
canonical grid at every sufficiently short observation horizon.
The three parameter-derivative bounds here are not hypotheses. -/
theorem dense_canonical_active_parameters (A : ℝ) (hA : 0 ≤ A) :
    ∃ τ K Cstar : ℝ,0 < τ ∧ 0 < K ∧ 0 < Cstar ∧
      ∀ {R T : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
        {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
        (hD : 31 ≤ D) (hT : 0 < T) (hTτ : T ≤ τ) {X : CbSmoothProfile→FixedDatumRaw}
        (hData : ∀ v∈profileOA A,IsSmoothFixedDatum T (X v))
        (hInit : ∀ v∈profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v)
        (j : ℕ) (ω : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z // z∈tbCentres R (G.m l.1)})),
        let Y (p : DenseGridParams R G.m) := denseCanonicalDatum (X (u+G.perturb p))
        ∀ (choice : FixedQChoice) (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht : t∈fixedTimeInterval T),
          PosteriorDerivativeBounds (denseCanonicalBlockLaw j choice Y ω) (G.a j) N t (G.m j) Cstar := by
  let C := denseActivePicardBounds A
  obtain ⟨τ,K,hτ,hK,hfam⟩ := w1_perturb_parameter_family_jets 6 C
  obtain ⟨K₀,hK₀,hInitParam⟩ := w1_perturb_initial_param (M:=6) C
  obtain ⟨K₁,hK₁,hfamily⟩ := hfam 1 le_rfl
  refine ⟨τ,K,K₀+6*K₁^3,hτ,hK,by positivity,?_⟩
  intro R T u V₀ k r D G hD hT hTτ X hData hInit j ω Y choice N hN t ht
  obtain ⟨u₀,_,H,hInitial⟩ := dense_local_active_block G hA hD j ω
  let m := G.m j
  let a := G.a j
  let ell := Fintype.card {z // z∈tbCentres R m}
  let B := densePicardBackground u₀
  let h (i : Fin ell) := bumpAt m (tbCen R m i)
  obtain ⟨f,φ,hf,hjet⟩ := hfamily m ell a B h H
  have hsub : fixedTimeInterval T⊆fixedTimeInterval (τ/1) :=
    Icc_subset_Icc_right (by simpa only [div_one] using hTτ)
  have hAux (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      IsFixedClassicalVlasovOn 2 T (f η) ∧ DenseShortFrame 2 T (f η) (φ η) ∧
      (∀ t∈fixedTimeInterval T,∀ z,f η t z=normalizedExpDensity
        (u+G.perturb (infoGram_patch_block j (ω,η))) (φ η 0 t z)) ∧
      (∀ t∈fixedTimeInterval T,∀ z,0 < f η t z) ∧
      (∀ t∈fixedTimeInterval T,∫ z,f η t z=1) ∧
      (∀ t∈fixedTimeInterval T,∀ x,|spatialDensity (f η) t x| ≤ K) ∧
      (∀ t∈fixedTimeInterval T,∀ x,‖rieszField 2 (f η) t x‖ ≤ K) := by
    obtain ⟨hinit,hcl,hφ,htr,hpos,hmass,hGc,hGd,hDG,hfields⟩ := hf η hη
    let F := CoulombCutoff.selfField 1 (f η)
    let V := CoulombCutoff.vlasovField F
    let K' : NNReal := ⟨K,hK.le⟩
    have hFlow : CoulombCutoff.IsTimeDepFlow V (φ η) :=
      (CoulombCutoff.isVlasovCharacteristic_iff 1 (f η) (φ η)).mp hφ
    have hVc : Continuous (Function.uncurry V) := by
      have hh := hGc.comp (show Continuous (fun p : ℝ×Phase=>(p.1,p.2.1)) by fun_prop)
      unfold V F CoulombCutoff.vlasovField Function.uncurry
      exact continuous_snd.snd.prodMk hh
    have hLip (s : ℝ) : LipschitzWith K' (F s) := by
      apply lipschitzWith_of_nnNorm_fderiv_le (hGd s)
      intro x
      rw [← NNReal.coe_le_coe,coe_nnNorm]
      change ‖fderiv ℝ (CoulombCutoff.selfField 1 (f η) s) x‖ ≤ K
      rw [← w1_riesz_coulomb_field]
      simpa only [mul_one] using (hfields s x).2.2
    have hFrame : DenseShortFrame 2 T (f η) (φ η) := by
      apply dense_short_frame_of_clamped_flow hVc (CoulombCutoff.lipschitzWith_vlasovField hLip) hFlow
      intro s _ z
      unfold V F CoulombCutoff.vlasovField RieszChaos.vlasovField
      rw [w1_riesz_coulomb_field]
      rfl
    refine ⟨dense_classical_restrict hcl hT (by simpa only [div_one] using hTτ),hFrame,?_,
      fun s _=>hpos s,fun s _=>hmass s,fun s _ x=>(hfields s x).1,fun s _ x=>(hfields s x).2.1⟩
    intro s hs z
    rw [htr s (hsub hs) z]
    exact congrFun (hInitial η hη) _
  have hTfer := dense_canonical_active_transfer G hData hInit j ω f φ hK.le hK.le hAux
  have hd := w1_perturb_posterior_from_jets H.a_pos hK₀.le hK₁ t
    (fun η hη z=>(hf η hη).2.2.2.2.1 t z)
    (hInitParam 1 m ell a B h H) (hjet t (hsub ht)) choice N hN
  have he (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      f η 0=w1PerturbDatum 1 B h η := (hf η hη).1
  refine hTfer.2 N t ht _ choice ⟨?_,hd.2⟩
  exact (infoGram_active_derivative_transfer (fun η=>f η 0) _ he hd.1).1

end RieszChaos.ProofsB
