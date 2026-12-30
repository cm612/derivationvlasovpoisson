module

public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.SchattenReduction
public import RieszChaos.ProofsB.I1TraceLog.TraceLogPerturb
public import RieszChaos.ProofsB.E4Inc.E4ScaleLedger
public import RieszChaos.ProofsB.Lead.SplFam
public import RieszChaos.ProofsB.Lead.KrnA

@[expose] public section
open MeasureTheory Filter Topology
open scoped InnerProduct

namespace RieszChaos.LimCovG

open RieszChaos RieszChaos.ProofsB

/-- **Composition bound (1).** For bounded measurable kernels `K, K'` on a probability
space representing operators `A, A'` with `A'` Hilbert–Schmidt, the iterated integral of
the squared composed kernel is at most `‖A‖² ‖A'‖_HS²`. -/
theorem lim_comp_hs {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K K' : Phase → Phase → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hK'm : Measurable (Function.uncurry K'))
    {CK CK' : ℝ} (hCK : 0 ≤ CK) (hCK' : 0 ≤ CK')
    (hKb : ∀ z z', |K z z'| ≤ CK) (hK'b : ∀ z z', |K' z z'| ≤ CK')
    {A A' : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hA : RepresentsIntegralOperator K A) (hA' : RepresentsIntegralOperator K' A')
    (h' : IsHilbertSchmidt A') :
    ∫ x, ∫ y, (∫ w, K x w * K' w y ∂μ) ^ 2 ∂μ ∂μ ≤ ‖A‖ ^ 2 * hsNorm A' h' ^ 2 := by
  have hcomp := representsIntegralOperator_kernelComposition hKm hK'm hCK hCK' hKb hK'b hA hA'
  obtain ⟨hAA, hle⟩ := isHilbertSchmidt_comp_bounded_left A A' h'
  have hKcm : Measurable (Function.uncurry (kernelComposition μ K K')) :=
    measurable_kernelComposition hKm hK'm
  have hbd : ∀ z z', |kernelComposition μ K K' z z'| ≤ CK * CK' := by
    intro z z'
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (C := CK * CK')
      (f := fun w => K z w * K' w z')
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKb z w) (hK'b w z') (abs_nonneg _) hCK)
    simpa [Real.norm_eq_abs, kernelComposition] using h1
  have hmem : MemLp (Function.uncurry (kernelComposition μ K K')) 2 (μ.prod μ) :=
    MemLp.of_bound hKcm.aestronglyMeasurable (CK * CK')
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        exact hbd p.1 p.2)
  have hint : Integrable (fun p : Phase × Phase => (kernelComposition μ K K' p.1 p.2) ^ 2)
      (μ.prod μ) := by
    simpa [Function.uncurry] using hmem.integrable_sq
  have hfin : hsNorm (A ∘L A') hAA ^ 2
      = ∫ x, ∫ y, (kernelComposition μ K K' x y) ^ 2 ∂μ ∂μ := by
    rw [krn_hsNorm_sq_eq hmem hcomp hAA]
    exact integral_prod _ hint
  have hle' : hsNorm (A ∘L A') hAA ≤ ‖A‖ * hsNorm A' h' := hle hAA
  have hsq : hsNorm (A ∘L A') hAA ^ 2 ≤ (‖A‖ * hsNorm A' h') ^ 2 :=
    pow_le_pow_left₀ (hsNorm_nonneg _ _) hle' 2
  rw [mul_pow] at hsq
  show ∫ x, ∫ y, (kernelComposition μ K K' x y) ^ 2 ∂μ ∂μ ≤ _
  rw [← hfin]
  exact hsq

/-- Operator norm is at most the Schatten-4 norm. -/
theorem lim_op_le_schatten4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (X : E →L[ℝ] E) (h : IsSchatten4 X) : ‖X‖ ≤ schatten4Norm X h := by
  have h1 : ‖(ContinuousLinearMap.adjoint X).comp X‖ ≤
      hsNorm ((ContinuousLinearMap.adjoint X).comp X) h :=
    RieszChaos.I1.opNorm_le_hsNorm h
  have hsq : ‖X‖ ^ 2 ≤ hsNorm ((ContinuousLinearMap.adjoint X).comp X) h := by
    have hc := ContinuousLinearMap.norm_adjoint_comp_self X
    rw [hc, ← sq] at h1
    exact h1
  unfold schatten4Norm
  calc ‖X‖ = Real.sqrt (‖X‖ ^ 2) := (Real.sqrt_sq (norm_nonneg X)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq

/-- Algebra of the linearised generator: `-(1 - U†U) = X†X + X† + X` with `X = U - 1`. -/
theorem lim_A_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E →L[ℝ] E) :
    -(1 - (ContinuousLinearMap.adjoint U).comp U) =
      (ContinuousLinearMap.adjoint (U - 1)).comp (U - 1)
        + ContinuousLinearMap.adjoint (U - 1) + (U - 1) := by
  rw [map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.one_def]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  abel

/-- **Operator bound (2).** `‖A_t^R‖ ≤ C t` uniformly in `N ≥ 1` and `t ∈ [0,T0]`. -/
theorem lim_A_op {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0,
      ‖A_t_R (D.ops.Ud N) t‖ ≤ C * t := by
  obtain ⟨M, C0, κ, hM1, hC0, hκ, hfam⟩ := lead_family D
  obtain ⟨K, hK0, hK⟩ := hfam 1 one_pos le_rfl
  have hT0 : 0 < T0 := D.base.hT0
  refine ⟨M ^ 2 * T0 + 2 * M, add_nonneg (mul_nonneg (sq_nonneg _) hT0.le) (by linarith),
    fun N hN t ht => ?_⟩
  obtain ⟨ht0, htT0⟩ := ht
  have hcut : softCutoffScale σ N ≤ 1 := E4Inc.softCutoffScale_le_one_of_pos D.base.hσ0 hN
  have F := hK N hN hcut
  obtain ⟨hX, hXb⟩ := F.X_four t ⟨ht0, htT0⟩
  have hXn : ‖D.ops.Ud N t 0 - 1‖ ≤ M * t := le_trans (lim_op_le_schatten4 _ hX) hXb
  have hA : A_t_R (D.ops.Ud N) t
      = -(1 - (ContinuousLinearMap.adjoint (D.ops.Ud N t 0)).comp (D.ops.Ud N t 0)) := rfl
  rw [hA, lim_A_identity]
  set X := D.ops.Ud N t 0 - 1 with hXdef
  have hadj : ‖ContinuousLinearMap.adjoint X‖ = ‖X‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint X
  have hcomp : ‖(ContinuousLinearMap.adjoint X).comp X‖ ≤ ‖X‖ * ‖X‖ := by
    calc ‖(ContinuousLinearMap.adjoint X).comp X‖
        ≤ ‖ContinuousLinearMap.adjoint X‖ * ‖X‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖X‖ * ‖X‖ := by rw [hadj]
  have hsum : ‖(ContinuousLinearMap.adjoint X).comp X + ContinuousLinearMap.adjoint X + X‖
      ≤ ‖X‖ * ‖X‖ + ‖X‖ + ‖X‖ := by
    have h1 := norm_add_le ((ContinuousLinearMap.adjoint X).comp X + ContinuousLinearMap.adjoint X) X
    have h2 := norm_add_le ((ContinuousLinearMap.adjoint X).comp X) (ContinuousLinearMap.adjoint X)
    rw [hadj] at h2
    linarith
  have hM0 : 0 ≤ M * t := mul_nonneg (by linarith) ht0
  have hsq : ‖X‖ * ‖X‖ ≤ (M * t) * (M * t) := mul_le_mul hXn hXn (norm_nonneg _) hM0
  have ht2 : t * t ≤ T0 * t := mul_le_mul_of_nonneg_right htT0 ht0
  nlinarith [mul_le_mul_of_nonneg_left ht2 (sq_nonneg M)]

end RieszChaos.LimCovG
