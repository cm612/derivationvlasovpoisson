module

public import RieszChaos.ProofsB.SoftReverse.SdoInc
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.Setting.LinearisedNodes
public import RieszChaos.Proofs.PulledBackContinuity2
public import RieszChaos.Proofs.BeKernelAlg
public import RieszChaos.ProofsB.ECM1WeakChainAdjoint

/-! # Increment identity for the two-point kernel `P` (prefix `sdx_`)

`P s t' - P s t = P t t' + Xᵀ P_{t,t'} + P_{t,t'} X + Xᵀ P_{t,t'} X`, where `X` is any continuous bounded kernel
of `U_{t,s} - 1`. Proved at the operator level from `sdo_increment`, then as kernels by uniqueness. -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Continuity and the sup bound of a composed kernel `∫ P z w * Q w z'`. -/
lemma sdx_kc_props {P Q : Phase → Phase → ℝ}
    (hP : Continuous (fun p : Phase × Phase => P p.1 p.2))
    (hQ : Continuous (fun p : Phase × Phase => Q p.1 p.2))
    {CP CQ : ℝ} (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ) :
    Continuous (fun p : Phase × Phase => kernelComposition μ P Q p.1 p.2) ∧
      ∀ z z', |kernelComposition μ P Q z z'| ≤ CP * CQ := by
  have hCP : 0 ≤ CP := (abs_nonneg _).trans (hPb 0 0)
  have hCQ : 0 ≤ CQ := (abs_nonneg _).trans (hQb 0 0)
  have hbd : ∀ z z', |kernelComposition μ P Q z z'| ≤ CP * CQ := by
    intro z z'
    unfold kernelComposition
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun w => P z w * Q w z') (C := CP * CQ)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hPb z w) (hQb w z') (abs_nonneg _) hCP)
    simpa [measure_univ] using h
  refine ⟨?_, hbd⟩
  have hcw : ∀ p : Phase × Phase, Continuous (fun w : Phase => P p.1 w * Q w p.2) := fun p =>
    ((hP.comp (continuous_const.prodMk continuous_id)).mul
      (hQ.comp (continuous_id.prodMk continuous_const)))
  have hcp : ∀ w : Phase, Continuous (fun p : Phase × Phase => P p.1 w * Q w p.2) := fun w =>
    ((hP.comp (continuous_fst.prodMk continuous_const)).mul
      (hQ.comp (continuous_const.prodMk continuous_snd)))
  unfold kernelComposition
  exact continuous_of_dominated (bound := fun _ => CP * CQ)
    (fun p => (hcw p).aestronglyMeasurable)
    (fun p => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hPb _ _) (hQb _ _) (abs_nonneg _) hCP)
    (integrable_const _) (ae_of_all _ fun w => hcp w)

/-- The transposed kernel is continuous when the kernel is. -/
lemma sdx_tk_cont {K : Phase → Phase → ℝ}
    (hK : Continuous (fun p : Phase × Phase => K p.1 p.2)) :
    Continuous (fun p : Phase × Phase => transposedKernel K p.1 p.2) :=
  hK.comp continuous_swap

/-- A bounded continuous kernel satisfies the Schur bounds on a probability space. -/
lemma sdx_schur {K : Phase → Phase → ℝ}
    (hK : Continuous (fun p : Phase × Phase => K p.1 p.2)) {B : ℝ} (hB : ∀ z z', |K z z'| ≤ B) :
    IsSchurKernel μ K := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hle : ∀ z z', ‖K z z'‖ₑ ≤ ENNReal.ofReal B := fun z z' => by
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hB z z')
  have hint : ∀ z : Phase, ∫⁻ z', ‖K z z'‖ₑ ∂μ ≤ ((Real.toNNReal B : NNReal) : ENNReal) :=
    fun z => by
      calc ∫⁻ z', ‖K z z'‖ₑ ∂μ ≤ ∫⁻ _ : Phase, ENNReal.ofReal B ∂μ :=
            lintegral_mono fun z' => hle z z'
        _ = ENNReal.ofReal B := by simp [measure_univ]
        _ = ((Real.toNNReal B : NNReal) : ENNReal) := rfl
  have hintc : ∀ z' : Phase, ∫⁻ z, ‖K z z'‖ₑ ∂μ ≤ ((Real.toNNReal B : NNReal) : ENNReal) :=
    fun z' => by
      calc ∫⁻ z, ‖K z z'‖ₑ ∂μ ≤ ∫⁻ _ : Phase, ENNReal.ofReal B ∂μ :=
            lintegral_mono fun z => hle z z'
        _ = ENNReal.ofReal B := by simp [measure_univ]
        _ = ((Real.toNNReal B : NNReal) : ENNReal) := rfl
  exact ⟨hK.measurable, ⟨Real.toNNReal B, ae_of_all _ hint⟩,
    ⟨Real.toNNReal B, ae_of_all _ hintc⟩⟩


/-- Integrability of `y ↦ K x y * g y` for a bounded continuous kernel and `g ∈ L²`. -/
lemma sdx_int_ok {K : Phase → Phase → ℝ} (hK : Continuous (fun p : Phase × Phase => K p.1 p.2))
    {B : ℝ} (hB : ∀ z z', |K z z'| ≤ B) (g : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => K x y * (g : Phase → ℝ) y) μ :=
  ae_of_all _ fun x => kp10_int_right (μ := μ) (X := fun y => K x y)
    (hK.comp (continuous_const.prodMk continuous_id)) (fun w => hB x w) g

/-- Sum of two continuous bounded kernels. -/
lemma sdx_sum_props {K1 K2 : Phase → Phase → ℝ}
    (h1 : Continuous (fun p : Phase × Phase => K1 p.1 p.2))
    (h2 : Continuous (fun p : Phase × Phase => K2 p.1 p.2))
    {B1 B2 : ℝ} (hb1 : ∀ z z', |K1 z z'| ≤ B1) (hb2 : ∀ z z', |K2 z z'| ≤ B2) :
    Continuous (fun p : Phase × Phase => K1 p.1 p.2 + K2 p.1 p.2) ∧
      ∀ z z', |K1 z z' + K2 z z'| ≤ B1 + B2 :=
  ⟨h1.add h2, fun z z' => (abs_add_le _ _).trans (add_le_add (hb1 z z') (hb2 z z'))⟩

open RieszChaos.ProofsB.M6 in
/-- **Increment identity (kernel form).** `X` is any continuous bounded kernel of `U_{t,s} - 1`. -/
theorem sdx_increment {C' d T : ℝ} {W : ℝ → Phase → Phase → ℝ} [μ.IsOpenPosMeasure]
    (O : SdyOps C' d T μ W) {s t t' : ℝ} (hs : s ∈ softTimeInterval T)
    (ht : t ∈ softTimeInterval T) (ht' : t' ∈ softTimeInterval T)
    (X : Phase → Phase → ℝ) (hXc : Continuous (fun p : Phase × Phase => X p.1 p.2))
    (hXb : ∃ B : ℝ, ∀ z z', |X z z'| ≤ B)
    (hX : RepresentsIntegralOperator X (O.U t s - 1)) :
    ∀ z z' : Phase, O.P s t' z z' - O.P s t z z' = O.P t t' z z'
      + ∫ w, X w z * O.P t t' w z' ∂μ + ∫ w', O.P t t' z w' * X w' z' ∂μ
      + ∫ w, ∫ w', X w z * O.P t t' w w' * X w' z' ∂μ ∂μ := by
  obtain ⟨B, hB⟩ := hXb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  set KP : ℝ := C' / d with hKP
  have hKP0 : 0 ≤ KP := (abs_nonneg _).trans (O.P_sup t ht t' ht' 0 0)
  have hPc : Continuous (fun p : Phase × Phase => O.P t t' p.1 p.2) :=
    (O.P_C1 t ht t' ht').continuous
  have hPb : ∀ z z', |O.P t t' z z'| ≤ KP := fun z z' => O.P_sup t ht t' ht' z z'
  have hPs : Continuous (fun p : Phase × Phase => O.P s t' p.1 p.2) :=
    (O.P_C1 s hs t' ht').continuous
  have hPs' : Continuous (fun p : Phase × Phase => O.P s t p.1 p.2) :=
    (O.P_C1 s hs t ht).continuous
  have hPsb : ∀ z z', |O.P s t' z z'| ≤ KP := fun z z' => O.P_sup s hs t' ht' z z'
  have hPsb' : ∀ z z', |O.P s t z z'| ≤ KP := fun z z' => O.P_sup s hs t ht z z'
  -- operator identity
  set Pop := P_R O.U t t' with hPop
  set Cop := O.U t s - 1 with hCop
  have hop : P_R O.U s t' - P_R O.U s t
      = Pop + Pop * Cop + (Cop†) * Pop + (Cop†) * (Pop * Cop) := by
    have hU : O.U t s = 1 + Cop := by rw [hCop]; abel
    have hadd : ∀ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (1 + A)† = 1 + A† := fun A => by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_add, star_one, ContinuousLinearMap.star_eq_adjoint]
    rw [sdo_increment O hs ht ht', hU, hadd]
    simp only [← ContinuousLinearMap.mul_def]
    noncomm_ring
  -- kernel representations of the four summands
  have hPr : RepresentsIntegralOperator (O.P t t') Pop := O.P_rep t ht t' ht'
  have hschur : IsSchurKernel μ X := sdx_schur hXc hB
  have hAd : RepresentsIntegralOperator (transposedKernel X) (Cop†) :=
    representsIntegralOperator_adjoint hschur hX
  have hXt : Continuous (fun p : Phase × Phase => transposedKernel X p.1 p.2) :=
    sdx_tk_cont hXc
  have hXtb : ∀ z z', |transposedKernel X z z'| ≤ B := fun z z' => hB z' z
  obtain ⟨hK2c, hK2b⟩ := sdx_kc_props (μ := μ) hPc hXc hPb hB
  have hK2 : RepresentsIntegralOperator (kernelComposition μ (O.P t t') X) (Pop * Cop) :=
    representsIntegralOperator_kernelComposition (P := O.P t t') (Q := X) hPc.measurable
      hXc.measurable hKP0 hB0 hPb hB hPr hX
  obtain ⟨hK3c, hK3b⟩ := sdx_kc_props (μ := μ) hXt hPc hXtb hPb
  have hK3 : RepresentsIntegralOperator (kernelComposition μ (transposedKernel X) (O.P t t'))
      (Cop† * Pop) :=
    representsIntegralOperator_kernelComposition (P := transposedKernel X) (Q := O.P t t')
      hXt.measurable hPc.measurable hB0 hKP0 hXtb hPb hAd hPr
  obtain ⟨hK4c, hK4b⟩ := sdx_kc_props (μ := μ) hXt hK2c hXtb hK2b
  have hK4 : RepresentsIntegralOperator
      (kernelComposition μ (transposedKernel X) (kernelComposition μ (O.P t t') X))
      (Cop† * (Pop * Cop)) :=
    representsIntegralOperator_kernelComposition (P := transposedKernel X)
      (Q := kernelComposition μ (O.P t t') X) hXt.measurable hK2c.measurable hB0
      (mul_nonneg hKP0 hB0) hXtb hK2b hAd hK2
  -- assemble the four summands into one kernel
  obtain ⟨hS1c, hS1b⟩ := sdx_sum_props (K1 := O.P t t') (K2 := kernelComposition μ (O.P t t') X)
    hPc hK2c hPb hK2b
  have hS12 := representsIntegralOperator_add (K1 := O.P t t')
    (K2 := kernelComposition μ (O.P t t') X) hPr hK2 (sdx_int_ok hPc hPb)
    (sdx_int_ok hK2c hK2b)
  obtain ⟨hS2c, hS2b⟩ := sdx_sum_props (K1 := fun z z' => O.P t t' z z'
    + kernelComposition μ (O.P t t') X z z') (K2 := kernelComposition μ (transposedKernel X) (O.P t t'))
    hS1c hK3c hS1b hK3b
  have hS123 := representsIntegralOperator_add (K1 := fun z z' => O.P t t' z z'
    + kernelComposition μ (O.P t t') X z z') (K2 := kernelComposition μ (transposedKernel X) (O.P t t'))
    hS12 hK3 (sdx_int_ok (K := fun z z' => O.P t t' z z'
    + kernelComposition μ (O.P t t') X z z') hS1c hS1b) (sdx_int_ok hK3c hK3b)
  obtain ⟨hS3c, hS3b⟩ := sdx_sum_props (K1 := fun z z' => O.P t t' z z'
    + kernelComposition μ (O.P t t') X z z' + kernelComposition μ (transposedKernel X) (O.P t t') z z')
    (K2 := kernelComposition μ (transposedKernel X) (kernelComposition μ (O.P t t') X))
    hS2c hK4c hS2b hK4b
  have hSall := representsIntegralOperator_add (K1 := fun z z' => O.P t t' z z'
    + kernelComposition μ (O.P t t') X z z' + kernelComposition μ (transposedKernel X) (O.P t t') z z')
    (K2 := kernelComposition μ (transposedKernel X) (kernelComposition μ (O.P t t') X))
    hS123 hK4 (sdx_int_ok (K := fun z z' => O.P t t' z z'
    + kernelComposition μ (O.P t t') X z z' + kernelComposition μ (transposedKernel X) (O.P t t') z z')
    hS2c hS2b) (sdx_int_ok hK4c hK4b)
  rw [← hop] at hSall
  -- the left-hand side kernel
  have hLrep := pr_represent_sub (K1 := O.P s t') (K2 := O.P s t) (O.P_rep s hs t' ht')
    (O.P_rep s hs t ht) (sdx_int_ok hPs hPsb) (sdx_int_ok hPs' hPsb')
  have hLc : Continuous (fun p : Phase × Phase => O.P s t' p.1 p.2 - O.P s t p.1 p.2) :=
    hPs.sub hPs'
  have hLb : ∃ C : ℝ, ∀ z z', |O.P s t' z z' - O.P s t z z'| ≤ C :=
    ⟨KP + KP, fun z z' => (abs_sub _ _).trans (add_le_add (hPsb z z') (hPsb' z z'))⟩
  have hSb : ∃ C : ℝ, ∀ z z', |(fun z z' => O.P t t' z z' + kernelComposition μ (O.P t t') X z z'
    + kernelComposition μ (transposedKernel X) (O.P t t') z z'
    + kernelComposition μ (transposedKernel X) (kernelComposition μ (O.P t t') X)
      z z') z z'| ≤ C := ⟨_, hS3b⟩
  have hfin := bq_unique (μ := μ) hLc hS3c hLb hSb hLrep hSall
  intro z z'
  have h := hfin z z'
  simp only [kernelComposition, transposedKernel, ← integral_const_mul, ← mul_assoc] at h
  rw [h]
  ring

end RieszChaos.ProofsB
