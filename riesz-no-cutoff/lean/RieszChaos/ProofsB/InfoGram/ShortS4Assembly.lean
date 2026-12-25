module

public import RieszChaos.ProofsB.InfoGram.ShortS4Endpoint
public import RieszChaos.ProofsB.InfoGram.ShortS4PhysicalComp
public import RieszChaos.ProofsB.InfoGram.ShortUniformGenerator
public import RieszChaos.ProofsB.InfoGram.ShortPropagatorNorm
public import RieszChaos.ProofsB.InfoGram.ShortSchattenDuhamelExplicit
public import RieszChaos.ProofsB.InfoGram.ShortSchattenRemainder

/-! # Uniform Schatten remainder for the actual short-time Coulomb propagator -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped InnerProduct InnerProductSpace

/-- The quadratic Hilbert–Schmidt correction is uniform for all actual
short profiles with common spatial density, field and score caps. -/
theorem infoGram_short_actual_schatten_remainder (T F B E : ℝ)
    (hT : 0<T) (hF : 0≤F) (hB : 0≤B) (hE : 0≤E) :
    ∃ C : ℝ,0≤C ∧ ∀ {f : ℝ→Phase→ℝ} (hf : SoftProfileCoulomb T f)
      (D : LinearisedPropagatorData 2 (T-1) f) (H : SoftVlasovFrameFields T f D.Φ)
      (hρ : ∀ s∈softTimeInterval T,∀ x,|spatialDensity f s x|≤F)
      (hψ : ∀ s∈softTimeInterval T,∀ z,‖velocityScore f s z‖≤B)
      (hfield : ∀ s∈softTimeInterval T,∀ x,‖rieszField 2 f s x‖≤E)
      (t : ℝ) (ht : t∈softTimeInterval T),
      ∃ h : IsHilbertSchmidt (schattenAdjointRemainder D t),
        hsNorm (schattenAdjointRemainder D t) h≤C*t^2 := by
  let C0 := (B*(1+E))^2*(F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1)
  let K := Real.sqrt (2*C0^2*(F*(4*Real.pi)+2))
  let C4 := Real.sqrt K
  let Q := B*(F*(4*Real.pi)+1+E)
  let M := Real.exp (Q*T)
  let C := (C4*M)^2+2*C4*(C4*M)
  have hC0 : 0≤C0 := by dsimp [C0]; positivity [Real.pi_pos]
  have hC4 : 0≤C4 := Real.sqrt_nonneg _
  have hQ : 0≤Q := by dsimp [Q]; positivity [Real.pi_pos]
  have hM : 0≤M := Real.exp_nonneg _
  have hC : 0≤C := by dsimp only [C]; positivity
  have he : profileTimeInterval (T-1)=softTimeInterval T := by
    unfold profileTimeInterval softTimeInterval
    rw [sub_add_cancel]
  refine ⟨C,hC,?_⟩
  intro f hf D H hρ hψ hfield t ht
  letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT
  have hProb (s : ℝ) (hs : s∈profileTimeInterval (T-1)) :
      IsProbabilityMeasure (vlasovMeasure f s) :=
    ecm1_isProbabilityMeasure_vlasovMeasure H inferInstance (he ▸ hs)
  have hPhys (s : ℝ) (hs : s∈profileTimeInterval (T-1)) :
      IsHilbertSchmidtKernel (vlasovMeasure f s) (schatten4PhysMajorant C0) ∧
        kernelHSNorm (vlasovMeasure f s) (schatten4PhysMajorant C0) ≤ K := by
    letI := hProb s hs
    exact infoGram_short_s4_endpoint hf (he ▸ hs) hF hC0 (hρ s (he ▸ hs))
  obtain ⟨hT4,hT4b⟩ := infoGram_short_schatten4_of_physical_comp D hC0
    (fun s hs=>(hPhys s hs).1) (K:=K) (fun s hs=>by
      letI := hProb s hs
      exact infoGram_short_s4_physical_comp hf (he ▸ hs) hF hE hB
        (hρ s (he ▸ hs)) (hfield s (he ▸ hs)) (hψ s (he ▸ hs)))
    (fun s hs=>by
      rw [kernelHSNorm_endpointMajorant_eq D.frame hs C0]
      exact (hPhys s hs).2)
  have hGen (s : ℝ) (hs : s∈profileTimeInterval (T-1)) : ‖D.Tfam s‖≤Q :=
    infoGram_short_uniform_generator hf H hT (he ▸ hs) hF hB hE
      (hρ s (he ▸ hs)) (hψ s (he ▸ hs)) (hfield s (he ▸ hs)) _ (D.propagator.represents s hs)
  have hT' : 0≤T-1+1 := by linarith
  have hNorm (s : ℝ) (hs : s∈profileTimeInterval (T-1)) : ‖D.Ufam s 0‖≤M := by
    have hh := infoGram_short_propagator_norm hQ hT' D hGen s hs
    rwa [sub_add_cancel] at hh
  obtain ⟨hU,hU'⟩ := infoGram_short_duhamel_schatten4_explicit D M hM hNorm C4 hC4 hT4 hT4b
  let hU4 (t : ℝ) (ht : t∈profileTimeInterval (T-1)) := (hU t ht).choose
  let hU4' (t : ℝ) (ht : t∈profileTimeInterval (T-1)) := (hU' t ht).choose
  let SI : ShortSchattenInputs D :=
    ⟨C4,hC4,hT4,hT4b,C4*M,mul_nonneg hC4 hM,hU4,fun s hs=>(hU s hs).choose_spec,
      hU4',fun s hs=>(hU' s hs).choose_spec⟩
  have hR := infoGram_short_adjoint_remainder_bound D SI (he.symm ▸ ht)
  exact ⟨hR.1,hR.2 hR.1⟩

end RieszChaos.ProofsB
