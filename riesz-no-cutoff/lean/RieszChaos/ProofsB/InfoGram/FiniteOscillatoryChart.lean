module

public import RieszChaos.ProofsB.InfoData.PerturbCompleteParameters
public import RieszChaos.ProofsB.InfoData.PerturbParameterFamilyJets
public import RieszChaos.ProofsB.InfoData.PerturbParamFamilyLip
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatorySmoothUpgrade

/-! # One physical chart type for both the finite law and the active truncations -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff

structure FiniteOscillatoryChart (T K L : ℝ) (g : Phase→ℝ) where
  f : ℝ→Phase→ℝ
  φ : ℝ→ℝ→Phase→Phase
  initial : f 0=g
  classical : IsFixedClassicalVlasovOn 2 T f
  characteristic : IsVlasovCharacteristic 1 f φ
  transport : ∀ t∈fixedTimeInterval T,∀ z,f t z=g (φ 0 t z)
  positive : ∀ t z,0<f t z
  mass : ∀ t,∫ z,f t z=1
  fieldContinuous : Continuous (fun p : ℝ×Pos=>selfField 1 f p.1 p.2)
  fieldDifferentiable : ∀ t,Differentiable ℝ (selfField 1 f t)
  fieldDerivativeContinuous : Continuous (fun p : ℝ×Pos=>fderiv ℝ (selfField 1 f p.1) p.2)
  caps : ∀ t x,|RieszChaos.spatialDensity f t x|≤K ∧ ‖rieszField 2 f t x‖≤K ∧
    ‖fderiv ℝ (rieszField 2 f t) x‖≤K*L

theorem fixed_oscillatory_active_charts (M : ℕ) (C : ℕ→ℝ) :
    ∃ τ₀ K : ℝ,0<τ₀ ∧ 0<K ∧
      ∀ L : ℝ,1≤L→∃ D : ℝ,1≤D ∧
      ∀ τ : ℝ,0<τ→τ≤τ₀→
      ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∃ P : ∀ η : ParameterSpace ell,η∈doubledParameterBox a ell →
        FiniteOscillatoryChart (τ/L) K L (w1PerturbDatum L B h η),
      ∃ f : ParameterSpace ell→ℝ→Phase→ℝ,
        (∀ η hη,(P η hη).f=f η) ∧
        ∀ t∈fixedTimeInterval (τ/L),W1ParameterLogJets (fun η=>f η t) a (D*(m:ℝ)^9) := by
  obtain ⟨τ₀,K,hτ₀,hK,H⟩ := w1_perturb_parameter_family_jets M C
  refine ⟨τ₀,K,hτ₀,hK,?_⟩
  intro L hL
  obtain ⟨D,hD,HD⟩ := H L hL
  refine ⟨D,hD,?_⟩
  intro τ hτ hτ' m ell a B h hI
  have hL' : 0<L := zero_lt_one.trans_le hL
  have hT : 0<τ/L := div_pos hτ hL'
  have hTT : τ/L≤τ₀/L := div_le_div_of_nonneg_right hτ' hL'.le
  have hsub : fixedTimeInterval (τ/L) ⊆ fixedTimeInterval (τ₀/L) := Icc_subset_Icc_right hTT
  obtain ⟨f,φ,hf,hJet⟩ := HD m ell a B h hI
  let P (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      FiniteOscillatoryChart (τ/L) K L (w1PerturbDatum L B h η) := by
    obtain ⟨h₀,hCl,hφ,hTr,hp,hm,hC,hd,hDC,hCaps⟩ := hf η hη
    exact ⟨f η,φ η,h₀,w1_fixedClassical_restrict hT hTT hCl,hφ,
      fun t ht=>hTr t (hsub ht),hp,hm,hC,hd,hDC,hCaps⟩
  refine ⟨P,f,?_,fun t ht=>hJet t (hsub ht)⟩
  intro η hη
  rfl

end RieszChaos.ProofsB
