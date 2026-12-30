module

public import RieszChaos.ProofsB.InfoGram.ShortGridSpectral
public import RieszChaos.ProofsB.InfoGram.ShortPropagatorSmall
public import RieszChaos.ProofsB.InfoGram.ShortUniformGenerator

/-! # A single spectral interval works for every actual short profile -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- Integrate the common Schur bound only over the physical short
strip. Both Fisher matrices share a profile-independent spectral
interval once their exact Gram identities are known. -/
theorem dense_uniform_pure_spectrum {T t R F B E F₀ f₀ : ℝ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (hT : 0 < T) (ht : t∈softTimeInterval T)
    (U : LinearisedPropagatorData 2 (T-1) f) (H : SoftVlasovFrameFields T f U.Φ)
    (hR : 0 ≤ R) (hF : 0 ≤ F) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hF₀ : 0 < F₀) (hf₀ : 0 < f₀)
    (hρ : ∀ s∈softTimeInterval T,∀ x,|spatialDensity f s x| ≤ F)
    (hψ : ∀ s∈softTimeInterval T,∀ z,‖velocityScore f s z‖ ≤ B)
    (hfield : ∀ s∈softTimeInterval T,∀ x,‖rieszField 2 f s x‖ ≤ E)
    (hu : ∀ p∈Metric.closedBall (0:Phase) (2*R+5),f 0 p ≤ F₀)
    (hl : ∀ p∈Metric.closedBall (0:Phase) (2*R+7),f₀ ≤ f 0 p)
    (m : ℕ) (hm : 1 ≤ m) :
    let K := B*(F*(4*Real.pi)+1+E)
    let c := f₀*((1/2:ℝ)^3*tbW)^2*(f₀*tbW^2/4096)/4
    let C := 9*(F₀*tbW^2/64)/4
    K*Real.exp (K*T)*t ≤ 1/2 →
    letI : IsFiniteMeasure (vlasovMeasure f 0) := U.finiteMeasure
    let b (i : Fin (Fintype.card {z // z∈tbCentres R m})) :=
      infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)
    matrixSpectralBounds c C (fun i j=>inner ℝ (b i) (b j)) ∧
      matrixSpectralBounds c C (fun i j=>inner ℝ (U.Ufam t 0 (b i)) (U.Ufam t 0 (b j))) := by
  intro K c C hsmall
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := soft_isProbabilityMeasure_zero hf hT
  intro b
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have he : profileTimeInterval (T-1)=softTimeInterval T := by
    simp only [profileTimeInterval,softTimeInterval,sub_add_cancel]
  have hGen (s : ℝ) (hs : s∈profileTimeInterval (T-1)) : ‖U.Tfam s‖ ≤ K := by
    have hs' := he ▸ hs
    exact infoGram_short_uniform_generator hf H hT hs' hF hB hE
      (hρ s hs') (hψ s hs') (hfield s hs') _ (U.propagator.represents s hs)
  have h := infoGram_short_propagator_small U hK hGen (he.symm ▸ ht)
  rw [sub_add_cancel] at h
  exact infoGram_short_grid_spectral (f:=f) R hR hm F₀ f₀ hF₀ hf₀ hu hl _
    (h.trans hsmall)

end RieszChaos.ProofsB
