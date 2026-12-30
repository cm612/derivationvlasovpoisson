module

public import RieszChaos.ProofsB.Lead.SplComp
public import RieszChaos.ProofsB.Lead.SfnD

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Schatten-4 bound of an operator represented by a physical kernel `Lk`, pulled
back to the initial frame by `Φ t 0`, from row/column bounds, a physical composition
majorant `A` with `∫∫ A² ≤ X`. -/
theorem spl_S4_transport {T0 t : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hfr : IsSoftVlasovFrameOn T0 f Φ) (ht : t ∈ softTimeInterval T0)
    [IsProbabilityMeasure (vlasovMeasure f 0)] [IsProbabilityMeasure (vlasovMeasure f t)]
    {Lk : Phase → Phase → ℝ} (hLmR : Measurable (fun q : Phase × Phase => Lk q.1 q.2))
    {c : ℝ} (hrow : ∀ w : Phase, ∫⁻ p, ‖Lk w p‖ₑ ∂(vlasovMeasure f t) ≤ ENNReal.ofReal c)
    (hcol : ∀ p : Phase, ∫⁻ w, ‖Lk w p‖ₑ ∂(vlasovMeasure f t) ≤ ENNReal.ofReal c)
    {A : Phase × Phase → ℝ} (hAm : Measurable A) (hA0 : ∀ z, 0 ≤ A z)
    (hcomp : ∀ᵐ z ∂((vlasovMeasure f t).prod (vlasovMeasure f t)),
      (∫⁻ w, ‖Lk w z.1‖ₑ * ‖Lk w z.2‖ₑ ∂(vlasovMeasure f t)) ≤ ENNReal.ofReal (A z))
    {X : ℝ} (hX : 0 ≤ X)
    (hA2 : ∫⁻ z, ENNReal.ofReal ((A z) ^ 2) ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
      ≤ ENNReal.ofReal X)
    {T : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hT : RepresentsIntegralOperator (fun z z' : Phase => Lk (Φ t 0 z) (Φ t 0 z')) T) :
    ∃ h : IsSchatten4 T, schatten4Norm T h ^ 2 ≤ Real.sqrt X := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, ht.1.trans ht.2⟩
  have hmp : MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t) :=
    hfr.pushes_measure t ht
  have hmpb : MeasurePreserving (Φ 0 t) (vlasovMeasure f t) (vlasovMeasure f 0) :=
    hfr.pushes_measure_backward t ht
  have hleft : Function.LeftInverse (Φ 0 t) (Φ t 0) := fun z => by
    have hc := hfr.composition 0 h0 t ht 0 h0 z
    rw [hfr.identity 0 h0 z] at hc
    exact hc
  have hright : ∀ y : Phase, Φ t 0 (Φ 0 t y) = y := fun y => by
    rw [hfr.composition t ht 0 h0 t ht y, hfr.identity t ht y]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun y => ⟨Φ 0 t y, hright y⟩
  have hemb : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse hmp.measurable
      (by rw [hrange]; exact MeasurableSet.univ) hmpb.measurable hleft
  have hmp2 : MeasurePreserving (Prod.map (Φ t 0) (Φ t 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
    hmp.prod hmp
  have emb2 : MeasurableEmbedding (Prod.map (Φ t 0) (Φ t 0)) :=
    MeasurableEmbedding.prodMap hemb hemb
  -- Schur data of the pulled-back kernel
  have hK0m : Measurable (Function.uncurry (fun z z' : Phase => Lk (Φ t 0 z) (Φ t 0 z'))) :=
    hLmR.comp emb2.measurable
  have hrowK : ∀ z : Phase, ∫⁻ z', ‖Lk (Φ t 0 z) (Φ t 0 z')‖ₑ ∂(vlasovMeasure f 0) ≤
      ENNReal.ofReal c := fun z => by
    have e := hmp.lintegral_comp_emb hemb (fun y => ‖Lk (Φ t 0 z) y‖ₑ)
    exact (le_of_eq e).trans (hrow (Φ t 0 z))
  have hcolK : ∀ z' : Phase, ∫⁻ z, ‖Lk (Φ t 0 z) (Φ t 0 z')‖ₑ ∂(vlasovMeasure f 0) ≤
      ENNReal.ofReal c := fun z' => by
    have e := hmp.lintegral_comp_emb hemb (fun y => ‖Lk y (Φ t 0 z')‖ₑ)
    exact (le_of_eq e).trans (hcol (Φ t 0 z'))
  have hK : Schatten4SchurData (vlasovMeasure f 0)
      (fun z z' : Phase => Lk (Φ t 0 z) (Φ t 0 z')) :=
    ⟨hK0m, ⟨c.toNNReal, Eventually.of_forall fun z => hrowK z⟩,
      ⟨c.toNNReal, Eventually.of_forall fun z' => hcolK z'⟩⟩
  -- integrability of the squared majorant
  have hAsq : MemLp (fun z : Phase × Phase => A z) 2 ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
    rw [memLp_two_iff_integrable_sq hAm.aestronglyMeasurable]
    refine ⟨(hAm.pow_const 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ z, ‖(A z) ^ 2‖ₑ ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
        = ∫⁻ z, ENNReal.ofReal ((A z) ^ 2) ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
          lintegral_congr fun z => Real.enorm_eq_ofReal (sq_nonneg _)
      _ ≤ ENNReal.ofReal X := hA2
      _ < ⊤ := ENNReal.ofReal_lt_top
  let A0 : Phase → Phase → ℝ := fun z z' => A (Φ t 0 z, Φ t 0 z')
  have hA_HS : IsHilbertSchmidtKernel (vlasovMeasure f 0) A0 := by
    unfold IsHilbertSchmidtKernel
    exact hAsq.comp_measurePreserving hmp2
  have hcompae : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      ∫⁻ w, ‖Lk (Φ t 0 w) (Φ t 0 p.1)‖ₑ * ‖Lk (Φ t 0 w) (Φ t 0 p.2)‖ₑ ∂(vlasovMeasure f 0)
        ≤ ENNReal.ofReal (A0 p.1 p.2) := by
    have htr := hmp2.quasiMeasurePreserving.ae hcomp
    filter_upwards [htr] with p hp
    calc ∫⁻ w, ‖Lk (Φ t 0 w) (Φ t 0 p.1)‖ₑ * ‖Lk (Φ t 0 w) (Φ t 0 p.2)‖ₑ
          ∂(vlasovMeasure f 0)
        = ∫⁻ y, ‖Lk y (Φ t 0 p.1)‖ₑ * ‖Lk y (Φ t 0 p.2)‖ₑ ∂(vlasovMeasure f t) :=
          hmp.lintegral_comp_emb hemb (fun y => ‖Lk y (Φ t 0 p.1)‖ₑ * ‖Lk y (Φ t 0 p.2)‖ₑ)
      _ ≤ ENNReal.ofReal (A0 p.1 p.2) := hp
  have hAB : Schatten4CompBound (vlasovMeasure f 0)
      (fun z z' : Phase => Lk (Φ t 0 z) (Φ t 0 z')) A0 :=
    ⟨hA_HS, Eventually.of_forall fun p => hA0 _, by
      filter_upwards [hcompae] with p hp
      simpa only [enorm_mul] using hp⟩
  obtain ⟨hT4, hsq⟩ := isSchatten4_of_compBound hK hAB hT
  have hsqNorm : kernelHSNormSq (vlasovMeasure f 0) A0 ≤ X := by
    unfold kernelHSNormSq
    have e : ∫ p : Phase × Phase, (A0 p.1 p.2) ^ 2 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        = ∫ z : Phase × Phase, (A z) ^ 2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
      hmp2.integral_comp emb2 (fun z : Phase × Phase => (A z) ^ 2)
    rw [e, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
      (hAm.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hX hA2
  exact ⟨hT4, (hsq hT4).trans (Real.sqrt_le_sqrt hsqNorm)⟩

end RieszChaos.ProofsB
