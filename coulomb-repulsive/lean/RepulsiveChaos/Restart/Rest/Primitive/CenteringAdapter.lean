module
public import RepulsiveChaos.Restart.Rest.Primitive.InnerAssembly

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- The checked IP3-3 interface implies the uniform correction estimate
needed to convert the centred large work to the raw pair-score work. -/
theorem centering_input_of_means (δ σ T pad Cdata cdata : ℝ) (χ : ℝ→ℝ)
    (hMean : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤ C*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) t a b ∂markLaw f t ∂markLaw f t| ≤ C*radiusR δ N) :
    CenteringInput δ σ T pad Cdata cdata χ := by
  obtain ⟨C,hC,N₀,h⟩ := hMean
  refine ⟨3*C,by positivity,N₀,?_⟩
  intro f hf N hN hN2 t ht z z'
  obtain ⟨hm,hmm⟩ := h f hf N hN hN2 t ht
  have hodd (x : Pos) : nearForce χ δ σ N (-x) = -nearForce χ δ σ N x := by
    unfold nearForce radialForce
    rw [norm_neg,coreForce_odd,smul_neg]
  have hsym (a b : Phase) : pairScore f (nearForce χ δ σ N) t a b = pairScore f (nearForce χ δ σ N) t b a := by
    exact tp_pairScore_symm (T:=T) (pad:=pad) (C:=Cdata) (c:=cdata) hodd t a b
  unfold centredScore centreKernel
  have he : (∫ a, pairScore f (nearForce χ δ σ N) t a z' ∂markLaw f t) =
      (∫ a, pairScore f (nearForce χ δ σ N) t z' a ∂markLaw f t) :=
    integral_congr_ae (ae_of_all _ fun a=>hsym a z')
  rw [he]
  have h1 := abs_le.mp (hm z)
  have h2 := abs_le.mp (hm z')
  have h3 := abs_le.mp hmm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end RepulsiveChaos.RestartRest
