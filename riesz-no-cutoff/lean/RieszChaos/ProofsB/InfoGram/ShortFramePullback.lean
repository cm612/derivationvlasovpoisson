module

public import RieszChaos.ProofsB.InfoGram.Transport
public import RieszChaos.ProofsB.Dense.SmoothDatumFrame

/-! # Exact Fisher pullback on the physical short time interval -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- The two directions of the actual short-time frame form a measurable
equivalence without extending the Vlasov solution beyond the interval. -/
noncomputable def infoGram_shortFrameEquiv {T : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    (hT : 0≤T) {t : ℝ} (ht : t∈softTimeInterval T) : Phase ≃ᵐ Phase :=
  { toFun := Φ t 0
    invFun := Φ 0 t
    left_inv := fun z=>(H.composition 0 ⟨le_rfl,hT⟩ t ht 0 ⟨le_rfl,hT⟩ z).trans
      (H.identity 0 ⟨le_rfl,hT⟩ z)
    right_inv := fun z=>(H.composition t ht 0 ⟨le_rfl,hT⟩ t ht z).trans (H.identity t ht z)
    measurable_toFun := (H.pushes_measure t ht).measurable
    measurable_invFun := (H.pushes_measure_backward t ht).measurable }

/-- A time Fisher matrix is exactly the Gram integral of its actual
score in the fixed Vlasov measure. The analytic task of identifying
that score with the linear propagator is kept separate. -/
theorem infoGram_short_frame_fisher {T : ℝ} {f : ℝ→Phase→ℝ} {ell : ℕ}
    {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    (hT : 0≤T) {t : ℝ} (ht : t∈softTimeInterval T)
    (g : ParameterSpace ell→Phase→ℝ) (a : ℝ) (η : ParameterSpace ell)
    (he : g η=f t) (hgm : Measurable (g η)) (hgn : ∀ z,0≤g η z) :
    fisherMatrix g a η = fun i j=>∫ z,
      fisherScore g a η (Φ t 0 z) i*fisherScore g a η (Φ t 0 z) j ∂(vlasovMeasure f 0) := by
  let e := infoGram_shortFrameEquiv H hT ht
  have heq : MeasurePreserving e (vlasovMeasure f 0)
      (volume.withDensity (fun z=>ENNReal.ofReal (g η z))) := by
    rw [he]
    exact H.pushes_measure t ht
  exact infoGram_fisher_pullback g a η _ e (fun i z=>fisherScore g a η (Φ t 0 z) i)
    hgm hgn heq (fun _=>Filter.EventuallyEq.rfl)

end RieszChaos.ProofsB
