module

public import RieszChaos.ProofsB.E4Free.E4FreeDerivRep
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.ECPairing
public import RieszChaos.ProofsB.E3.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Difference of two represented integral operators. -/
lemma representsIntegralOperator_sub_e4 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K1 K2 : Phase → Phase → ℝ}
    {T1 T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h1 : RepresentsIntegralOperator K1 T1) (h2 : RepresentsIntegralOperator K2 T2)
    (hi1 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K1 x y * (g : Phase → ℝ) y) μ)
    (hi2 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K2 x y * (g : Phase → ℝ) y) μ) :
    RepresentsIntegralOperator (fun z z' => K1 z z' - K2 z z') (T1 - T2) := by
  intro g
  filter_upwards [h1 g, h2 g, hi1 g, hi2 g, Lp.coeFn_sub (T1 g) (T2 g)] with x e1 e2 i1 i2 es
  have hsubg : (T1 - T2) g = T1 g - T2 g := rfl
  rw [hsubg, es, Pi.sub_apply, e1, e2, ← integral_sub i1 i2]
  congr 1
  funext y
  simp only [sub_mul]

/-- Joint continuity in the phase pair of a kernel composition of continuous
bounded kernels on a probability space. -/
lemma continuous_kernelComposition_e4 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPc : Continuous (fun p : Phase × Phase => P p.1 p.2))
    (hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ) :
    Continuous (fun p : Phase × Phase => kernelComposition μ P Q p.1 p.2) := by
  refine continuous_of_dominated
    (F := fun (p : Phase × Phase) (w : Phase) => P p.1 w * Q w p.2)
    (bound := fun _ : Phase => CP * CQ) ?_ ?_ ?_ ?_
  · intro p
    have h1 : Continuous (fun w : Phase => P p.1 w) :=
      hPc.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun w : Phase => Q w p.2) :=
      hQc.comp (continuous_id.prodMk continuous_const)
    exact (h1.mul h2).aestronglyMeasurable
  · intro p
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hPb p.1 w) (hQb w p.2) (abs_nonneg _) hCP0
  · exact integrable_const (CP * CQ)
  · filter_upwards with w
    have h1 : Continuous (fun p : Phase × Phase => P p.1 w) :=
      hPc.comp (continuous_fst.prodMk continuous_const)
    have h2 : Continuous (fun p : Phase × Phase => Q w p.2) :=
      hQc.comp (continuous_const.prodMk continuous_snd)
    exact h1.mul h2

/-- Representation of the canonical difference kernel `qKernelD`. -/
lemma qKernelD_represents_e4
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    RepresentsIntegralOperator (qKernelD D N s t t')
      (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) := by
  let μ0 := vlasovMeasure f 0
  have hK1 : RepresentsIntegralOperator (D.ops.Pkernel N s t') (P_R (D.ops.Ud N) s t') :=
    D.ops.Pkernel_rep N s hs t' ht'
  have hK2 : RepresentsIntegralOperator (D.ops.Pkernel N s t) (P_R (D.ops.Ud N) s t) :=
    D.ops.Pkernel_rep N s hs t ht
  have hKm1 : Measurable (Function.uncurry (D.ops.Pkernel N s t')) :=
    (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
  have hKm2 : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hb1 : ∀ z z', ‖D.ops.Pkernel N s t' z z'‖ ≤ CP / softCutoffScale σ N := by
    intro z z'
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using hCP N hN s hs t' ht' z z'
  have hb2 : ∀ z z', ‖D.ops.Pkernel N s t z z'‖ ≤ CP / softCutoffScale σ N := by
    intro z z'
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using hCP N hN s hs t ht z z'
  have hi1 : ∀ g : Lp ℝ 2 μ0, ∀ᵐ x ∂μ0,
      Integrable (fun y => D.ops.Pkernel N s t' x y * (g : Phase → ℝ) y) μ0 :=
    fun g => Filter.Eventually.of_forall fun x =>
      RieszChaos.Proofs.hk_integrable_mul hKm1 hb1 x g
  have hi2 : ∀ g : Lp ℝ 2 μ0, ∀ᵐ x ∂μ0,
      Integrable (fun y => D.ops.Pkernel N s t x y * (g : Phase → ℝ) y) μ0 :=
    fun g => Filter.Eventually.of_forall fun x =>
      RieszChaos.Proofs.hk_integrable_mul hKm2 hb2 x g
  have hsub := representsIntegralOperator_sub_e4 (μ := μ0) hK1 hK2 hi1 hi2
  exact hsub

end RieszChaos.ProofsB.E4Inc
