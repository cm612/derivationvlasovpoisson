module
public import RieszChaos.ProofsB.InfoData.VariantInitialGram
public import RieszChaos.ProofsB.InfoData.VariantTimeGram

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- The genuine linearised parameter score identifies both Fisher
matrices with the centered initial bump frame. -/
theorem w1_variant_fisher_frame {R a t : ℝ} {m : ℕ} {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (g₀ g : ParameterSpace (Fintype.card {z // z∈tbCentres R m})→Phase→ℝ)
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m}))
    (h0 : g₀ η=f 0) (ht : g η=f t)
    (hp0 : ∀ z,0≤f 0 z) (hm0 : Measurable (f 0))
    (hp : ∀ z,0≤f t z) (hm : Measurable (f t))
    (hscore : ∀ i z,fisherScore g₀ a η z i =
      bumpAt m (tbCen R m i) z - ∫ w,bumpAt m (tbCen R m i) w*g₀ η w)
    {Φ : ℝ→ℝ→Phase→Phase}
    (hpush : MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hemb : MeasurableEmbedding (Φ t 0))
    (U : Lp ℝ 2 (vlasovMeasure f 0)→L[ℝ]Lp ℝ 2 (vlasovMeasure f 0))
    (w₀ w₁ : Fin (Fintype.card {z // z∈tbCentres R m})→Lp ℝ 2 (vlasovMeasure f 0))
    (hw₀ : ∀ i,(w₀ i : Phase→ℝ)=ᵐ[vlasovMeasure f 0] fun z=>fisherScore g₀ a η z i)
    (hw₁ : ∀ i,(w₁ i : Phase→ℝ)=ᵐ[vlasovMeasure f 0] fun z=>fisherScore g a η (Φ t 0 z) i)
    (hU : ∀ i,w₁ i=U (w₀ i)) :
    let b := fun i=>infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)
    fisherMatrix g₀ a η = (fun i j=>inner ℝ (b i) (b j)) ∧
    fisherMatrix g a η = fun i j=>inner ℝ (U (b i)) (U (b j)) := by
  intro b
  have H0 := w1_variant_active_initial_gram hp0 hm0 g₀ η h0 hscore
  have hmean (i : Fin (Fintype.card {z // z∈tbCentres R m})) :
      (∫ w,bumpAt m (tbCen R m i) w*g₀ η w) = ∫ w,bumpAt m (tbCen R m i) w ∂(vlasovMeasure f 0) := by
    rw [w1_variant_vlasov_integral hp0 hm0]
    apply integral_congr_ae
    exact ae_of_all _ fun w=>by rw [h0]; dsimp only; rw [smul_eq_mul,mul_comm]
  have hB (i : Fin (Fintype.card {z // z∈tbCentres R m})) : w₀ i=b i := by
    have H : (b i : Phase→ℝ)=ᵐ[vlasovMeasure f 0] centredBump (vlasovMeasure f 0) m (tbCen R m i) :=
      ((centredBump_isSmoothBounded m (tbCen R m i)).memLp (μ:=vlasovMeasure f 0)).coeFn_toLp
    apply Lp.ext
    filter_upwards [hw₀ i,H] with z hz hz'
    rw [hz,hz',hscore,hmean]
    rfl
  have Ht := w1_variant_time_gram g η ht hp hm hpush hemb w₁ hw₁
  refine ⟨?_,?_⟩
  · ext i j
    rw [H0]
    rfl
  · ext i j
    rw [Ht]
    change inner ℝ (w₁ i) (w₁ j)=_
    rw [hU,hU,hB,hB]

end RieszChaos.ProofsB
