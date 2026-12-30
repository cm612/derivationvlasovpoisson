module

public import RieszChaos.ProofsB.M2FourthPair.IncrementFrameBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal BigOperators
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc RieszChaos.ProofsB.SoftGrad

namespace RieszChaos.ProofsB.M2PairFourth

/-- Pullback invariance of the squared row-`L²` integral
`∫ (∫ F²)²` along the backward Vlasov characteristic. -/
lemma rowSq_pullback_backward_eq
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {F : Phase → Phase → ℝ} (hFm : Measurable (Function.uncurry F))
    {C : ℝ} (hFb : ∀ z z', |F z z'| ≤ C) :
    (∫ x : Phase,
        (∫ z : Phase, (F (D.Φ 0 s x) (D.Φ 0 s z)) ^ 2 ∂(vlasovMeasure f s)) ^ 2
        ∂(vlasovMeasure f s))
      = (∫ x : Phase,
        (∫ z : Phase, (F x z) ^ 2 ∂(vlasovMeasure f 0)) ^ 2
        ∂(vlasovMeasure f 0)) := by
  have hT0 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hs
  have hmapB : MeasurePreserving (D.Φ 0 s) (vlasovMeasure f s) (vlasovMeasure f 0) :=
    D.frame.pushes_measure_backward s hs
  have hemb := phi_backward_measurableEmbedding D hs
  let gF : Phase → ℝ := fun x => ∫ z : Phase, (F x z) ^ 2 ∂(vlasovMeasure f 0)
  have hinner : ∀ x : Phase,
      (∫ z : Phase, (F (D.Φ 0 s x) (D.Φ 0 s z)) ^ 2 ∂(vlasovMeasure f s)) =
        gF (D.Φ 0 s x) := by
    intro x
    have hslice : Measurable (fun y : Phase => (F (D.Φ 0 s x) y) ^ 2) := by
      have h := hFm.comp ((measurable_const : Measurable fun _ : Phase => D.Φ 0 s x).prodMk
        measurable_id)
      exact h.pow_const 2
    have h := hmapB.integral_comp hemb (fun y : Phase => (F (D.Φ 0 s x) y) ^ 2)
    exact h
  calc
    (∫ x : Phase,
        (∫ z : Phase, (F (D.Φ 0 s x) (D.Φ 0 s z)) ^ 2 ∂(vlasovMeasure f s)) ^ 2
        ∂(vlasovMeasure f s))
      = ∫ x : Phase, (gF (D.Φ 0 s x)) ^ 2 ∂(vlasovMeasure f s) := by
          simp_rw [hinner]
    _ = ∫ x : Phase, (gF x) ^ 2 ∂(vlasovMeasure f 0) := by
          exact hmapB.integral_comp hemb (fun x : Phase => (gF x) ^ 2)
    _ = (∫ x : Phase,
        (∫ z : Phase, (F x z) ^ 2 ∂(vlasovMeasure f 0)) ^ 2
        ∂(vlasovMeasure f 0)) := by rfl

/-- Bound on `∫ (∫ F²)²` from the Hilbert–Schmidt bound and a pointwise row
`L²` bound for a bounded measurable symmetric kernel `F`. -/
lemma rowSq_integral_le_of_hs_row
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {F : Phase → Phase → ℝ}
    (hFm : Measurable (Function.uncurry F)) {CF B : ℝ} (hCF0 : 0 ≤ CF)
    (hFb : ∀ z z', |F z z'| ≤ CF) (hB0 : 0 ≤ B)
    (hHS : kernelHSSq μ F ≤ B ^ 2)
    (hrow : ∀ x : Phase, rowL2 μ F x ≤ B) :
    ∫ x : Phase, (∫ y : Phase, (F x y) ^ 2 ∂μ) ^ 2 ∂μ ≤ B ^ 4 := by
  let g : Phase → ℝ := fun x => ∫ y : Phase, (F x y) ^ 2 ∂μ
  have hgm : Measurable g := by
    have hF2m : Measurable (fun p : Phase × Phase => (F p.1 p.2) ^ 2) := hFm.pow_const 2
    have h := (hF2m.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    simpa [g] using h
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => integral_nonneg fun y => sq_nonneg _
  have hg_le : ∀ x, g x ≤ CF ^ 2 := by
    intro x
    have hslice : Measurable (fun y : Phase => (F x y) ^ 2) :=
      ((hFm.comp ((measurable_const : Measurable fun _ : Phase => x).prodMk measurable_id)).pow_const 2)
    have hint : Integrable (fun y : Phase => (F x y) ^ 2) μ := by
      refine integrable_of_bounded_prob (C := CF ^ 2) hslice (by positivity) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFb x y) 2
    calc g x = ∫ y : Phase, (F x y) ^ 2 ∂μ := rfl
      _ ≤ ∫ _y : Phase, CF ^ 2 ∂μ := by
          refine integral_mono hint (integrable_const (CF ^ 2)) (fun y => ?_)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hFb x y) 2
      _ = CF ^ 2 := by simp [integral_const, probReal_univ]
  have hg_int : Integrable g μ := by
    refine integrable_of_bounded_prob (C := CF ^ 2) hgm (sq_nonneg CF) (fun x => ?_)
    rw [abs_of_nonneg (hg_nonneg x)]
    exact hg_le x
  have hg2_int : Integrable (fun x : Phase => (g x) ^ 2) μ := by
    refine integrable_of_bounded_prob (C := (CF ^ 2) ^ 2) (hgm.pow_const 2) (by positivity)
      (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hg_nonneg x) (hg_le x) 2
  have hpt : ∀ x : Phase, (g x) ^ 2 ≤ B ^ 2 * g x := by
    intro x
    have hgrow : g x ≤ B ^ 2 := by
      have hsq := rowL2_sq μ F x
      have h1 : (rowL2 μ F x) ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrow x) 2
      rwa [hsq] at h1
    nlinarith [hg_nonneg x, hgrow]
  have hI2 : Integrable (fun x : Phase => B ^ 2 * g x) μ := by
    simpa [mul_comm] using hg_int.const_mul (B ^ 2)
  have hmono := integral_mono hg2_int hI2 hpt
  have hHSeq : kernelHSSq μ F = ∫ x : Phase, g x ∂μ := rfl
  calc ∫ x : Phase, (∫ y : Phase, (F x y) ^ 2 ∂μ) ^ 2 ∂μ
      = ∫ x : Phase, (g x) ^ 2 ∂μ := rfl
    _ ≤ ∫ x : Phase, B ^ 2 * g x ∂μ := hmono
    _ = B ^ 2 * ∫ x : Phase, g x ∂μ := by
        rw [show (fun x : Phase => B ^ 2 * g x) = fun x => B ^ 2 * g x from rfl]
        exact integral_const_mul _ _
    _ = B ^ 2 * kernelHSSq μ F := by rw [hHSeq]
    _ ≤ B ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hHS (sq_nonneg B)
    _ = B ^ 4 := by ring

end RieszChaos.ProofsB.M2PairFourth
