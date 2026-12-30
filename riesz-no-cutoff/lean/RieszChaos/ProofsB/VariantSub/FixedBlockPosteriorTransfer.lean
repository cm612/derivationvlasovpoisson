module

public import RieszChaos.ProofsB.VariantSub.FixedBlockRegularity
public import RieszChaos.ProofsB.VariantSub.FixedBlockReferenceError
public import RieszChaos.ProofsB.VariantSub.FixedBlockMatrixTransfer

/-! # From a fixed Coulomb block to the actual large-N posterior inputs -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem variant_fixed_block_posterior_transfer {Ω : Type*} {ell m n₀ : ℕ} {a t c C D C₀ G : ℝ}
    (ha : 0<a) (hc : 0<c) (hD : 1≤D) (hC₀ : 0≤C₀) (hG : 0<G) (hn₀ : 0<n₀)
    (f₀ : Ω → ParameterSpace ell → Phase → ℝ) (fC : Ω → ParameterSpace ell → Phase → ℝ)
    (f : ℕ → Ω → ParameterSpace ell → ℝ → Phase → ℝ)
    (hRef : ∀ ω,
      let P : ParameterizedLaw ell := ⟨f₀ ω,fun _ _=>fC ω⟩
      FisherSpectralBounds P a n₀ t c C ∧
      ∀ η∈doubledParameterBox a ell,G ≤ posteriorPositivePartHSSq P a n₀ n₀ t η)
    (hInit : ∀ ω,paramLogDerivativeBound (f₀ ω) a m C₀ ∧
      JointMeasurableOnDoubledBox (f₀ ω) a ∧
      ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (f₀ ω η))
    (hCoul : ∀ ω,paramLogDerivativeBound (fC ω) a m (C₀+6*D^3) ∧
      JointMeasurableOnDoubledBox (fC ω) a ∧
      ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (fC ω η))
    (hReg : ∀ N,2≤N→∀ ω,
      W1ParameterLogJets (fun η=>f N ω η t) a (D*(m:ℝ)^9) ∧
      JointMeasurableOnDoubledBox (fun η=>f N ω η t) a ∧
      ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (f N ω η t))
    (hLog : ∀ ε>0,∀ᶠ N in atTop,∀ ω η,η∈doubledParameterBox a ell→∀ z,
      |Real.log (f N ω η t z)-Real.log (fC ω η z)| ≤ ε) :
    ∀ᶠ N in atTop,∀ ω choice,
      let Q : ParameterizedLaw ell := ⟨f₀ ω,fun n s η=>fixedQ choice (f N ω η) n s⟩
      FisherSpectralBounds Q a N t (c/2) (C+c/2) ∧
      PosteriorDerivativeBounds Q a N t m (C₀+6*D^3) ∧
      PosteriorDensityAssumptions Q a N t ∧
      ∀ η∈doubledParameterBox a ell,G/4 ≤ posteriorFullHSSq Q a N t η := by
  let L := C₀+6*D^3
  let q := min ((c/2)^2) (G/4)
  let δ := Real.sqrt q/((ell:ℝ)+1)
  have hq : 0<q := lt_min (by positivity) (by positivity)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hB : (ell:ℝ)^2*δ^2 ≤ q := by
    have hh : (ell:ℝ)*δ ≤ Real.sqrt q := by
      dsimp [δ]
      rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (ell:ℝ)+1)]
      nlinarith [Real.sqrt_nonneg q]
    have h := pow_le_pow_left₀ (show 0≤(ell:ℝ)*δ by positivity) hh 2
    rwa [mul_pow,Real.sq_sqrt hq.le] at h
  obtain ⟨ε,hε,Hε⟩ := variant_fixed_block_reference_error (ell:=ell) (m:=m) ha
    (show 0≤L by dsimp [L]; positivity) hδ
  filter_upwards [eventually_ge_atTop 2,Hε,hLog ε hε] with N hN hn hE
  intro ω choice Q
  let P : ParameterizedLaw ell := ⟨f₀ ω,fun _ _=>fC ω⟩
  have hs : FisherSpectralBounds P a N t c C := (hRef ω).1
  have hg (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) : G ≤ posteriorPositivePartHSSq P a N N t η := by
    have hp : posteriorP N N=1 := div_self (by exact_mod_cast (show 0<N by omega).ne')
    have hp₀ : posteriorP n₀ n₀=1 := div_self (by exact_mod_cast hn₀.ne')
    simpa only [posteriorPositivePartHSSq,posteriorMatrixDifference,hp,hp₀,one_smul,fisherTime,P] using (hRef ω).2 η hη
  obtain ⟨hI,hM₀,hP₀⟩ := hInit ω
  obtain ⟨hJ,hMt,hPt⟩ := hReg N hN ω
  obtain ⟨hCd,hCm,hCp⟩ := hCoul ω
  obtain ⟨hDer,hAss⟩ := variant_fixed_block_regularity ha hD hC₀ hN (f₀ ω) (f N ω)
    hI hJ hP₀ hPt hM₀ hMt choice
  obtain ⟨hDerP,hAssP⟩ := variant_fixed_block_regularity ha hD hC₀ hN (f₀ ω) (f N ω)
    hI hJ hP₀ hPt hM₀ hMt .pure
  have hCi := infoGram_active_fisher_integrable ha _ hCm hCd hCp
  have hErr (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) (i j : Fin ell) :
      |fisherTime Q a N t η i j-fisherTime P a N t η i j| ≤ δ := by
    have hQ : (fun η=>fixedQ choice (fun _=>f N ω η t) N 0)=Q.qt N t := by
      funext η z
      cases choice <;> rfl
    have hh := hn (fun η=>f N ω η t) (fC ω) hDerP.2 hCd hPt hCp hAssP.2.2.2.2.2 hCi
      (hE ω) choice (by rw [hQ]; exact hAss.2.2.2.2.2) η hη i j
    rw [hQ] at hh
    exact hh
  obtain ⟨hspec,hgain⟩ := variant_fixed_block_matrix_transfer (show 0<N by omega)
    P Q a t c C G δ hc hG.le hδ.le rfl hs hg hB hErr
  exact ⟨hspec,hDer,hAss,hgain⟩

end RieszChaos.ProofsB
