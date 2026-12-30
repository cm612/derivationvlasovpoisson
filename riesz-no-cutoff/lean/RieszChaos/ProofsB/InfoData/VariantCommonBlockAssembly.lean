module
public import RieszChaos.ProofsB.InfoData.VariantActiveFamily
public import RieszChaos.ProofsB.InfoData.VariantCommonSelection
public import RieszChaos.ProofsB.InfoData.VariantInformationFamily

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter CoulombCutoff
open scoped Topology

/-- Package any checked collection of local active posterior certificates
into one common measurable finite-datum family. The solution selected
from a fixed block is independent of the selected active description. -/
theorem w1_variant_common_block_assembly {M : ℕ} {T U L R K V A c KL τ Qstab : ℝ}
    {W : ℕ  →  ℕ  →  ℝ} {C : ℕ  →  ℝ} {α ρ : ℕ  →  ℝ} {χ : ℝ  →  ℝ}
    (hT : 0  <  T) (hTU : T  ≤  U) (hL : 1  ≤  L) (hR : 0  ≤  R) (hK : 0  ≤  K) (hA : 0  ≤  A)
    (hC : ∀ r,0  ≤  C r) (hχ : VariantTailCutoff χ) (hα : ∀ N≥2,1 < α N ∧ α N ≤ 2) (hρ : ∀ N≥2,0 ≤ ρ N)
    (hQ : ∀ {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Nonempty Ω]
      (M : ℕ) (T L R K A B : ℝ) (α ρ : ℕ → ℝ) (χ : ℝ → ℝ),
      0 < T → 0 < L → 0 ≤ R → 0 ≤ K → 0 ≤ A → 0 ≤ B → VariantTailCutoff χ → 
      (∀ N≥2,1 < α N ∧ α N ≤ 2) → (∀ N≥2,0 ≤ ρ N) → 
      Qstab*A*B*Real.exp ((1+K*L)*T)*T ≤ 1/2 → 
      ∀ (u : Ω → BoundedContinuousFunction Phase ℝ),Continuous u → 
      ∀ (P : ∀ ω,W1VariantSelectedProfile M T L R K A B α ρ χ (u ω)),
        ∃ (x : Ω → VariantDatumRaw) (S : (N : ℕ) → ℝ → Config N → Config N),
          (∀ ω,IsFiniteVariantDatum M T α ρ χ (x ω)) ∧
          (∀ ω,variantDatumInitial (x ω)=w1VariantCommonInitial L (u ω)) ∧
          (∀ ω,variantDatumFlows (x ω)=S) ∧
          (∀ ω,∀ P' : W1VariantSelectedProfile M T L R K A B α ρ χ (u ω),
            ∀ N≥2,∀ t∈fixedTimeInterval T,variantDatumProfile (x ω) N t=variantDatumProfile P'.x N t) ∧
          ∀ N choice t,Measurable (fun ω=>variantDatumAffinity (x ω) N choice t))
    (hsmall : Qstab*A*((3+3*C 1)*L)*Real.exp ((1+K*L)*T)*T ≤ 1/2)
    (ell m : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j,0 < a j)
    (h : ∀ j,Fin (ell j) → BoundedContinuousFunction Phase ℝ)
    (hu : Continuous (w1VariantSeries (fun j=>a j/2) h))
    (B : ∀ j,((k : {k : ℕ // k≠j}) → ParameterSpace (ell k.1)) → Phase → ℝ)
    (HB : ∀ j p,W1PerturbInput M (m j) (ell j) (a j) C (B j p) (fun i=>h j i))
    (HE : ∀ j p,∀ η∈doubledParameterBox (a j/2) (ell j),∀ z,
      w1VariantSeries (fun k=>a k/2) h (infoGram_patch_block j (p,η)) z =
        B j p z+∑ i,η i*h j i z)
    (P : ∀ j p,W1VariantActiveFamily M (ell j) (m j) (a j) U L R K V A c KL τ W α ρ χ
      (B j p) (fun i=>h j i)) :
    ∃ x : (∀ k,ParameterSpace (ell k)) → VariantDatumRaw,
      (∀ p,IsFiniteVariantDatum M T α ρ χ (x p)) ∧
      (∀ N choice t,Measurable (fun p=>variantDatumAffinity (x p) N choice t)) ∧
      ∀ (j N : ℕ) (hN : 2 ≤ N) (choice : FixedQChoice) {t : ℝ} (ht : t∈fixedTimeInterval T)
        (c C' Cstar I : ℝ),
        (∀ p,
          let D : ParameterizedLaw (ell j) := ⟨fun η=>variantDatumProfile ((P j p).x η) N 0,
            fun n s η=>fixedQ choice (variantDatumProfile ((P j p).x η) N) n s⟩
          PosteriorDerivativeBounds D (a j/4) N t (m j) Cstar ∧ PosteriorDensityAssumptions D (a j/4) N t ∧
          FisherSpectralBounds D (a j/4) N t c C' ∧
          ∀ η∈doubledParameterBox (a j/4) (ell j),I ≤ posteriorFullHSSq D (a j/4) N t η)  → 
        Nonempty (W1VariantBlockCertificate (α:=α) (ρ:=ρ) (χ:=χ) j (m j) M N (a j/4) T t c C' Cstar I choice x
          (Measure.infinitePi fun k : {k : ℕ // k≠j}=>uniformParameterMeasure (a k.1/4) (ell k.1))) := by
  classical
  let Ω := ∀ k,ParameterSpace (ell k)
  let u := w1VariantSeries (fun j=>a j/2) h
  have hsub (j : ℕ) : doubledParameterBox (a j/2) (ell j)⊆doubledParameterBox (a j) (ell j) :=
    fun η hη i=>(hη i).trans (by linarith [ha j])
  let Psel (j : ℕ) (p : (k : {k : ℕ // k≠j}) → ParameterSpace (ell k.1))
      (η : ParameterSpace (ell j)) (hη : η∈doubledParameterBox (a j/2) (ell j)) :
        W1VariantSelectedProfile M T L R K A ((3+3*C 1)*L) α ρ χ (u (infoGram_patch_block j (p,η))) :=
    w1_variant_selected_of_active hT hTU hL _ _ (HB j p) η (hsub j hη) _ (HE j p η hη)
      ((P j p).x η) (fun N=>(P j p).Φ N η) ((P j p).valid η (hsub j hη)) ((P j p).initial η (hsub j hη))
      (fun N hN=>(P j p).flow N hN η (hsub j hη)) (fun N hN=>(P j p).tr N hN η (hsub j hη))
      (fun N hN=>(P j p).lip N hN η (hsub j hη)) (fun N hN s hs=>(P j p).field N hN η (hsub j hη) s)
      (fun N hN=>(P j p).cap N hN η (hsub j hη))
  have hclip (p : Ω) : w1VariantFrozenParam (a 0) (p 0)∈doubledParameterBox (a 0/2) (ell 0) := by
    change ∀ i, |w1VariantFrozenParam (a 0) (p 0) i| ≤ 2*(a 0/2)
    intro i
    convert w1_variant_frozen_param_bound (ha 0).le (p 0) i using 1 <;> ring
  let Pg (p : Ω) : W1VariantSelectedProfile M T L R K A ((3+3*C 1)*L) α ρ χ (u p) := by
    have he : u p = u (infoGram_patch_block 0 ((fun k=>p k.1),w1VariantFrozenParam (a 0) (p 0))) := w1_variant_series_clip_active a (fun j=>(ha j).le) h p 0
    rw [he]
    exact Psel 0 (fun k=>p k.1) (w1VariantFrozenParam (a 0) (p 0)) (hclip p)
  obtain ⟨x,S,hdata,hinit,hS,hprofile,hmeas⟩ := hQ M T L R K A ((3+3*C 1)*L) α ρ χ hT
    (zero_lt_one.trans_le hL) hR hK hA (by positivity [hC 1]) hχ hα hρ hsmall u hu Pg
  refine ⟨x,hdata,hmeas,?_⟩
  intro j N hN choice t ht cs Cs Cstar I Hloc
  let D (p : (k : {k : ℕ // k≠j}) → ParameterSpace (ell k.1)) : ParameterizedLaw (ell j) :=
    ⟨fun η=>variantDatumProfile ((P j p).x η) N 0,fun n s η=>fixedQ choice (variantDatumProfile ((P j p).x η) N) n s⟩
  let S' := w1_variantFlowMod (ρ N) (S N)
  have hflow : W1PosteriorMeasureFlow S' := by
    let p₀ : Ω := fun _=>0
    have HH := (hdata p₀).flows N hN
    rw [hS p₀] at HH
    exact w1_variant_posterior_measure_flow HH
  refine ⟨⟨D,fun _=>S',?_,?_⟩⟩
  · exact ae_of_all _ fun p=>by
      filter_upwards [ae_mem_parameterBox (show 0 < a j/4 by positivity [ha j])] with η hη
      have hη' : η∈doubledParameterBox (a j/2) (ell j) := fun i=>(hη i).trans (by linarith [ha j])
      have hP := hprofile (infoGram_patch_block j (p,η)) (Psel j p η hη') N hN
      change ∀ s ∈ fixedTimeInterval T,variantDatumProfile (x (infoGram_patch_block j (p,η))) N s = variantDatumProfile ((P j p).x η) N s at hP
      have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hT.le⟩
      refine ⟨hdata _,by rw [hS],?_,?_⟩
      · exact (hP 0 h0).symm
      · funext z
        change fixedQ choice (variantDatumProfile ((P j p).x η) N) N t z = fixedQ choice (variantDatumProfile (x (infoGram_patch_block j (p,η))) N) N t z
        cases choice <;> simp only [fixedQ_pure,fixedQ_mixture,hP t ht]
  · exact ae_of_all _ fun p=>⟨(Hloc p).1,(Hloc p).2.1,hflow,(Hloc p).2.2.1,(Hloc p).2.2.2⟩

end RieszChaos.ProofsB
