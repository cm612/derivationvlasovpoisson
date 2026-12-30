module
public import RieszChaos.ProofsB.InfoData.VariantFisherGap
public import RieszChaos.ProofsB.InfoData.VariantActualFisherFrame
public import RieszChaos.ProofsB.InfoGram.ShortGridSpectral

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

/-- The two exact pure Fisher matrices obey common spectral bounds
and have the full (not positive-part) squared Hilbert--Schmidt gap. -/
theorem w1_variant_pure_certificate {T t : ℝ} {f : ℝ→Phase→ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (D : W1VariantOperatorData T (vlasovMeasure f 0))
    (ht : t∈fixedTimeInterval T)
    (hcent : ∀ s∈fixedTimeInterval T,IsSeparatelyCentredKernel (vlasovMeasure f 0) (D.K s))
    (hS : ∀ s∈fixedTimeInterval T,IsSchurKernel (vlasovMeasure f 0) (D.K s))
    (R F f₀ : ℝ) (hR : 0≤R) (hF : 0<F) (hf₀ : 0<f₀) {m : ℕ} (hm : 1≤m)
    (hupper : ∀ q∈closedBall (0:Phase) (2*R+5),f 0 q≤F)
    (hlow : ∀ q∈closedBall (0:Phase) (2*R+7),f₀≤f 0 q)
    (hU : ‖D.Ufam t 0-1‖≤1/2)
    (hJ : ∀ a b,inner ℝ (infoGram_bumpLp (vlasovMeasure f 0) m a)
      (J_t D.Tfam t (infoGram_bumpLp (vlasovMeasure f 0) m b))=
      w1_variantEntry f (J_kernel D.K t) m a b)
    (hR' : IsHilbertSchmidt (w1VariantAdjointRemainder D t))
    {G : ℝ} (hsmall : (F*tbW^2/64)^2*hsNormSq (w1VariantAdjointRemainder D t) hR'≤G/4)
    (hEntry : G≤∑ a∈tbCentres R m,∑ b∈tbCentres R m,(w1_variantEntry f (J_kernel D.K t) m a b)^2)
    (P : ParameterizedLaw (Fintype.card {z // z∈tbCentres R m})) (a : ℝ) (N : ℕ)
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m}))
    (h0 : fisherInitial P a η = fun i j=>inner ℝ
      (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)) (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m j)))
    (ht' : fisherTime P a N t η = fun i j=>inner ℝ
      (D.Ufam t 0 (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)))
      (D.Ufam t 0 (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m j)))) :
    let c := f₀*((1/2:ℝ)^3*tbW)^2*(f₀*tbW^2/4096)/4
    let C := 9*(F*tbW^2/64)/4
    matrixSpectralBounds c C (fisherInitial P a η) ∧
    matrixSpectralBounds c C (fisherTime P a N t η) ∧
    G/4≤posteriorFullHSSq P a N t η := by
  intro c C
  have H := infoGram_short_grid_spectral R hR hm F f₀ hF hf₀ hupper hlow (D.Ufam t 0) hU
  refine ⟨h0 ▸ H.1,ht' ▸ H.2,?_⟩
  have hlow' (q : Phase) (hq : q∈closedBall (0:Phase) (2*R+5)) : f₀≤f 0 q :=
    hlow q (closedBall_subset_closedBall (by linarith) hq)
  have hpos (a : Phase) (ha : a∈tbCentres R m) : 0<tbDen (vlasovMeasure f 0) m a :=
    (by have := tbW_pos; positivity : 0<f₀*tbW^2/4096).trans_le
      (infoGram_initial_bump_sq_lower hR hf₀ hlow' hm (tb_centres_mem_ball hR hm ha))
  have hden (a : Phase) (ha : a∈tbCentres R m) :
      tbDen (vlasovMeasure f 0) m a≤F*tbW^2/64 :=
    infoGram_initial_bump_sq_upper hR hF.le hupper hm (tb_centres_mem_ball hR hm ha)
  have Hgap := w1_variant_fisher_gap D ht hcent hS R (show 0<m by omega)
    (show 0≤F*tbW^2/64 by positivity) hpos hden hJ hR' hsmall hEntry
  unfold posteriorFullHSSq
  rw [ht',h0]
  exact Hgap

end RieszChaos.ProofsB
