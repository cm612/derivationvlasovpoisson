module
public import RieszChaos.ProofsB.InfoData.VariantCentring
public import RieszChaos.ProofsB.InfoGram.CenteredEntry

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

/-- The exact physical-time Fisher matrix equals the Gram of
the transported parameter scores in the fixed initial Hilbert space. -/
theorem w1_variant_time_gram {ell : ℕ} {a t : ℝ}
    (g : ParameterSpace ell→Phase→ℝ) (η : ParameterSpace ell)
    {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hf : g η=f t) (hp : ∀ z,0≤f t z) (hm : Measurable (f t))
    (hpush : MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hemb : MeasurableEmbedding (Φ t 0))
    (w : Fin ell→Lp ℝ 2 (vlasovMeasure f 0))
    (hw : ∀ i,(w i : Phase→ℝ)=ᵐ[vlasovMeasure f 0] fun z=>fisherScore g a η (Φ t 0 z) i) :
    fisherMatrix g a η=fun i j=>inner ℝ (w i) (w j) := by
  ext i j
  rw [L2.inner_def]
  simp only [Real.inner_apply,fisherMatrix]
  change (∫ z,fisherScore g a η z i*fisherScore g a η z j*g η z) =
    ∫ z,(w i : Phase→ℝ) z*(w j : Phase→ℝ) z ∂(vlasovMeasure f 0)
  have hE : (∫ z,(w i : Phase→ℝ) z*(w j : Phase→ℝ) z ∂(vlasovMeasure f 0)) =
      ∫ z,fisherScore g a η (Φ t 0 z) i*fisherScore g a η (Φ t 0 z) j ∂(vlasovMeasure f 0) := by
    apply integral_congr_ae
    filter_upwards [hw i,hw j] with z hi hj
    rw [hi,hj]
  rw [hE,hpush.integral_comp hemb (fun z=>fisherScore g a η z i*fisherScore g a η z j),
    w1_variant_vlasov_integral hp hm,hf]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  simp only [smul_eq_mul]
  ring

end RieszChaos.ProofsB
