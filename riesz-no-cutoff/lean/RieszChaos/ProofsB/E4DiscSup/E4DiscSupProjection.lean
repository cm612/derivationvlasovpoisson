module

public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupIncrement
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.HSkernel
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinalCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

set_option maxHeartbeats 790000 in
/-- Projection bound for a bounded left kernel `P` representing a
Hilbert–Schmidt operator and a Schur kernel `Q` representing a bounded
operator.  `Q` need not be pointwise bounded. -/
lemma kernelHSSq_projection_le_of_schur {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (fun p : Phase × Phase => P p.1 p.2))
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2))
    {CP Ccol Crow : ℝ} (hCP0 : 0 ≤ CP) (hCcol0 : 0 ≤ Ccol) (hCrow0 : 0 ≤ Crow)
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |Q w z'| ∂μ) ≤ ENNReal.ofReal Ccol)
    (hQrow : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |Q z w| ∂μ) ≤ ENNReal.ofReal Crow)
    {TP TQ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hTP : RepresentsIntegralOperator P TP) (hTQ : RepresentsIntegralOperator Q TQ)
    (hHS : IsHilbertSchmidt TP) :
    kernelHSSq μ (fun z z' => kernelComposition μ P Q z z' +
        kernelComposition μ (transposedKernel Q) P z z') ≤
      (2 * hsNorm TP hHS * ‖TQ‖) ^ 2 := by
  have hPmU : Measurable (Function.uncurry P) := by
    change Measurable (fun p : Phase × Phase => P p.1 p.2); exact hPm
  have hQmU : Measurable (Function.uncurry Q) := by
    change Measurable (fun p : Phase × Phase => Q p.1 p.2); exact hQm
  have hQtm : Measurable (fun p : Phase × Phase => transposedKernel Q p.1 p.2) := by
    change Measurable (fun p : Phase × Phase => Q p.2 p.1)
    exact hQm.comp measurable_swap
  have hQtmU : Measurable (Function.uncurry (transposedKernel Q)) := by
    change Measurable (fun p : Phase × Phase => transposedKernel Q p.1 p.2); exact hQtm
  -- integrability and real column bounds
  have hcol_int : ∀ z' : Phase, Integrable (fun w : Phase => |Q w z'|) μ := by
    intro z'
    have hq := measurable_slice_left hQm z'
    exact (integrable_of_lintegral_ofReal_le hq hCcol0 (hQcol z')).abs
  have hcol_bound : ∀ z' : Phase, ∫ w : Phase, |Q w z'| ∂μ ≤ Ccol := by
    intro z'
    have hq := measurable_slice_left hQm z'
    have hint : Integrable (fun w : Phase => Q w z') μ :=
      integrable_of_lintegral_ofReal_le hq hCcol0 (hQcol z')
    have hof : ENNReal.ofReal (∫ w : Phase, |Q w z'| ∂μ) =
        ∫⁻ w : Phase, ENNReal.ofReal |Q w z'| ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hint.abs
        (Filter.Eventually.of_forall fun w => abs_nonneg _)
    have h := hQcol z'
    rw [← hof] at h
    exact (ENNReal.ofReal_le_ofReal_iff hCcol0).mp h
  -- representations of the two compositions
  have hcomp1 : RepresentsIntegralOperator (kernelComposition μ P Q) (TP ∘L TQ) :=
    representsIntegralOperator_kernelComposition_of_left_bdd_col hPm hQm hCP0 hCcol0
      hPb hcol_int hcol_bound hTP hTQ
  have hSchur : IsSchurKernel μ Q := by
    refine ⟨hQmU, ?_, ?_⟩
    · refine ⟨NNReal.mk Crow hCrow0, ?_⟩
      filter_upwards with z
      have hEq : (fun w : Phase => ‖Q z w‖ₑ) = fun w : Phase => ENNReal.ofReal |Q z w| := by
        funext w; rw [Real.eNorm_eq_ofReal_abs]
      rw [hEq, ← ENNReal.ofReal_eq_coe_nnreal hCrow0]
      exact hQrow z
    · refine ⟨NNReal.mk Ccol hCcol0, ?_⟩
      filter_upwards with z'
      have hEq : (fun w : Phase => ‖Q w z'‖ₑ) = fun w : Phase => ENNReal.ofReal |Q w z'| := by
        funext w; rw [Real.eNorm_eq_ofReal_abs]
      rw [hEq, ← ENNReal.ofReal_eq_coe_nnreal hCcol0]
      exact hQcol z'
  have hTQadj : RepresentsIntegralOperator (transposedKernel Q)
      (ContinuousLinearMap.adjoint TQ) :=
    RieszChaos.Proofs.representsIntegralOperator_adjoint_proof hSchur hTQ
  have hrow_trans_int : ∀ z : Phase,
      Integrable (fun w : Phase => |transposedKernel Q z w|) μ := by
    intro z
    simpa [transposedKernel] using hcol_int z
  have hrow_trans_bound : ∀ z : Phase,
      ∫ w : Phase, |transposedKernel Q z w| ∂μ ≤ Ccol := by
    intro z
    simpa [transposedKernel] using hcol_bound z
  have hcomp2 : RepresentsIntegralOperator
      (kernelComposition μ (transposedKernel Q) P)
      (ContinuousLinearMap.adjoint TQ ∘L TP) :=
    representsIntegralOperator_kernelComposition_of_row_l1_right_bdd
      hQtm hPm hCcol0 hCP0 hPb hrow_trans_int hrow_trans_bound hTQadj hTP
  -- boundedness and slice integrability of the two kernels
  have hQcol_enn : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |Q w z'| ∂μ) ≤ ENNReal.ofReal Ccol := hQcol
  have hqrow_enn : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |transposedKernel Q z w| ∂μ) ≤
        ENNReal.ofReal Ccol := by
    intro z
    simpa [transposedKernel] using hQcol z
  have hH1b : ∀ z z', |kernelComposition μ P Q z z'| ≤ CP * Ccol :=
    fun z z' => abs_kernelComposition_le_of_lintegral_col hPmU hQmU hCP0 hCcol0 hPb
      hQcol_enn z z'
  have hH2b : ∀ z z',
      |kernelComposition μ (transposedKernel Q) P z z'| ≤ Ccol * CP :=
    fun z z' => abs_kernelComposition_le_of_lintegral_row hQtmU hPmU hCcol0 hCP0 hPb
      hqrow_enn z z'
  let R : Phase → Phase → ℝ := fun z z' =>
    kernelComposition μ P Q z z' + kernelComposition μ (transposedKernel Q) P z z'
  have hRb_abs : ∀ z z', |R z z'| ≤ 2 * (CP * Ccol) := by
    intro z z'
    calc |R z z'|
        = |kernelComposition μ P Q z z' +
            kernelComposition μ (transposedKernel Q) P z z'| := rfl
      _ ≤ |kernelComposition μ P Q z z'| +
          |kernelComposition μ (transposedKernel Q) P z z'| := abs_add_le _ _
      _ ≤ CP * Ccol + Ccol * CP := add_le_add (hH1b z z') (hH2b z z')
      _ = 2 * (CP * Ccol) := by ring
  have hRb : ∀ z z', ‖R z z'‖ ≤ 2 * (CP * Ccol) := by
    intro z z'; rw [Real.norm_eq_abs]; exact hRb_abs z z'
  have hcomp1m : Measurable (Function.uncurry (kernelComposition μ P Q)) :=
    measurable_kernelComposition hPmU hQmU
  have hcomp2m : Measurable (Function.uncurry
      (kernelComposition μ (transposedKernel Q) P)) :=
    measurable_kernelComposition (measurable_uncurry_transposed hQmU) hPmU
  have hRmeasU : Measurable (Function.uncurry R) := by
    change Measurable (fun p : Phase × Phase =>
      kernelComposition μ P Q p.1 p.2 +
        kernelComposition μ (transposedKernel Q) P p.1 p.2)
    exact hcomp1m.add hcomp2m
  have hi1 : ∀ g : Lp ℝ 2 μ, ∀ᵐ z ∂μ,
      Integrable (fun y : Phase => kernelComposition μ P Q z y * (g : Phase → ℝ) y) μ := by
    intro g
    filter_upwards with z
    exact RieszChaos.Proofs.hk_integrable_mul hcomp1m
      (fun z y => by rw [Real.norm_eq_abs]; exact hH1b z y) z g
  have hi2 : ∀ g : Lp ℝ 2 μ, ∀ᵐ z ∂μ,
      Integrable (fun y : Phase =>
        kernelComposition μ (transposedKernel Q) P z y * (g : Phase → ℝ) y) μ := by
    intro g
    filter_upwards with z
    exact RieszChaos.Proofs.hk_integrable_mul hcomp2m
      (fun z y => by rw [Real.norm_eq_abs]; exact hH2b z y) z g
  have hRrep : RepresentsIntegralOperator R
      ((TP ∘L TQ) + (ContinuousLinearMap.adjoint TQ ∘L TP)) :=
    representsIntegralOperator_add hcomp1 hcomp2 hi1 hi2
  -- Hilbert–Schmidt norm bound
  obtain ⟨ι, e, hcount⟩ := hk_exists_countable_basis μ
  have : Countable ι := hcount
  have hHS1 : IsHilbertSchmidt (TP ∘L TQ) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_comp_right hHS TQ
  have hHS2 : IsHilbertSchmidt (ContinuousLinearMap.adjoint TQ ∘L TP) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_comp_left (ContinuousLinearMap.adjoint TQ) hHS
  have hN1 : ‖RieszChaos.Proofs.hlJ e (TP ∘L TQ)‖ ≤ hsNorm TP hHS * ‖TQ‖ := by
    have h := RieszChaos.Proofs.hl_norm_comp_right hHS TQ e
    rwa [hl_norm_eq_hsNorm e hHS] at h
  have hN2 : ‖RieszChaos.Proofs.hlJ e
      (ContinuousLinearMap.adjoint TQ ∘L TP)‖ ≤ ‖TQ‖ * hsNorm TP hHS := by
    have h := RieszChaos.Proofs.hl_norm_comp_left (ContinuousLinearMap.adjoint TQ) hHS e
    have hn : ‖ContinuousLinearMap.adjoint TQ‖ = ‖TQ‖ := by simp
    have h2 : ‖RieszChaos.Proofs.hlJ e TP‖ = hsNorm TP hHS :=
      hl_norm_eq_hsNorm e hHS
    rwa [hn, h2] at h
  have hNsum : ‖RieszChaos.Proofs.hlJ e
      ((TP ∘L TQ) + (ContinuousLinearMap.adjoint TQ ∘L TP))‖ ≤
      2 * hsNorm TP hHS * ‖TQ‖ := by
    rw [RieszChaos.Proofs.hl_add hHS1 hHS2 e]
    calc ‖RieszChaos.Proofs.hlJ e (TP ∘L TQ) +
          RieszChaos.Proofs.hlJ e (ContinuousLinearMap.adjoint TQ ∘L TP)‖
        ≤ ‖RieszChaos.Proofs.hlJ e (TP ∘L TQ)‖ +
            ‖RieszChaos.Proofs.hlJ e (ContinuousLinearMap.adjoint TQ ∘L TP)‖ :=
          norm_add_le _ _
      _ ≤ hsNorm TP hHS * ‖TQ‖ + ‖TQ‖ * hsNorm TP hHS := add_le_add hN1 hN2
      _ = 2 * hsNorm TP hHS * ‖TQ‖ := by ring
  have hEq : kernelHSSq μ R =
      ‖RieszChaos.Proofs.hlJ e
        ((TP ∘L TQ) + (ContinuousLinearMap.adjoint TQ ∘L TP))‖ ^ 2 := by
    unfold kernelHSSq
    exact (hk_norm_sq e hRmeasU hRb hRrep).symm
  rw [hEq]
  exact pow_le_pow_left₀ (norm_nonneg _) hNsum 2

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

set_option maxHeartbeats 790000 in
/-- The operator represented by the canonical difference kernel
`qKernelD` is Hilbert–Schmidt with norm bounded by the row supremum. -/
lemma qKernelD_operator_hs_norm {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {Mrow : ℝ} (hMrow0 : 0 ≤ Mrow)
    (hrow : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow) :
    ∃ hHS : IsHilbertSchmidt
        (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t),
      hsNorm (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS ≤ Mrow := by
  have hNpos : 0 < N := by omega
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  let Q : Phase → Phase → ℝ := qKernelD D N s t t'
  have hPm1 : Measurable (fun p : Phase × Phase =>
      D.ops.Pkernel N s t' p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs t' ht').continuous.measurable
  have hPm2 : Measurable (fun p : Phase × Phase =>
      D.ops.Pkernel N s t p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    dsimp only [Q]
    unfold qKernelD
    exact hPm1.sub hPm2
  have hQmU : Measurable (Function.uncurry Q) := by
    change Measurable (fun p : Phase × Phase => Q p.1 p.2); exact hQm
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  let Cb : ℝ := 2 * CP / softCutoffScale σ N
  have hCb0 : 0 ≤ Cb := by
    dsimp [Cb]
    exact div_nonneg (mul_nonneg (by norm_num) hCP0) hdpos.le
  have hQb : ∀ z z', ‖Q z z'‖ ≤ Cb := by
    intro z z'
    rw [Real.norm_eq_abs]
    have h1 := hCP N hN s hs t' ht' z z'
    have h2 := hCP N hN s hs t ht z z'
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h1 h2
    have hQeq : |Q z z'| = |D.ops.Pkernel N s t' z z' - D.ops.Pkernel N s t z z'| := by
      dsimp only [Q]
      unfold qKernelD
      rfl
    rw [hQeq]
    have hCb_eq : Cb = CP * (softCutoffScale σ N)⁻¹ +
        CP * (softCutoffScale σ N)⁻¹ := by
      dsimp [Cb]; rw [div_eq_mul_inv]; ring
    linarith [hsub, h1, h2, hCb_eq]
  have hKernelHS : IsHilbertSchmidtKernel (vlasovMeasure f 0) Q :=
    RieszChaos.Proofs.hk_isHilbertSchmidtKernel hQmU hQb
  have hrep : RepresentsIntegralOperator Q
      (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) := by
    dsimp only [Q]
    exact qKernelD_represents_e4 D hN hs ht ht'
  have hHS : IsHilbertSchmidt (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) :=
    RieszChaos.Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof hKernelHS hrep
  refine ⟨hHS, ?_⟩
  -- bound the squared kernel norm by the row supremum
  have hrowL2_le : ∀ z : Phase,
      SoftGrad.rowL2 (vlasovMeasure f 0) Q z ≤ Mrow := by
    intro z
    exact (qKernelD_rowL2_le_rowSupL2 D hN hs ht ht' z).trans hrow
  have hinner_eq : ∀ z : Phase,
      ∫ z' : Phase, (Q z z') ^ 2 ∂(vlasovMeasure f 0) =
        (SoftGrad.rowL2 (vlasovMeasure f 0) Q z) ^ 2 := by
    intro z
    exact (SoftGrad.rowL2_sq (vlasovMeasure f 0) Q z).symm
  have hinner_int : ∀ z : Phase,
      Integrable (fun z' : Phase => (Q z z') ^ 2) (vlasovMeasure f 0) := by
    intro z
    have hmeas : AEStronglyMeasurable (fun z' : Phase => (Q z z') ^ 2)
        (vlasovMeasure f 0) := by
      have h := (hQm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk
        measurable_id)).pow_const 2
      exact h.aestronglyMeasurable
    refine Integrable.of_bound hmeas (Cb ^ 2) (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb z z') 2
  have hinner_le : ∀ z : Phase,
      (∫ z' : Phase, (Q z z') ^ 2 ∂(vlasovMeasure f 0)) ≤ Mrow ^ 2 := by
    intro z
    rw [hinner_eq z]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrowL2_le z) 2
  have houter_meas : AEStronglyMeasurable (fun z : Phase =>
      ∫ z' : Phase, (Q z z') ^ 2 ∂(vlasovMeasure f 0)) (vlasovMeasure f 0) :=
    (hQm.pow_const 2).aestronglyMeasurable.integral_prod_right'
  have houter_int : Integrable (fun z : Phase =>
      ∫ z' : Phase, (Q z z') ^ 2 ∂(vlasovMeasure f 0)) (vlasovMeasure f 0) := by
    refine Integrable.of_bound houter_meas (Mrow ^ 2) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hinner_le z
  have hHSSq_le : kernelHSSq (vlasovMeasure f 0) Q ≤ Mrow ^ 2 := by
    unfold kernelHSSq
    have hmono := integral_mono houter_int (integrable_const (Mrow ^ 2)) hinner_le
    have hconst : (∫ _z : Phase, Mrow ^ 2 ∂(vlasovMeasure f 0)) = Mrow ^ 2 := by
      rw [integral_const, probReal_univ, one_smul]
    rwa [hconst] at hmono
  have hsqrt_eq : kernelHSNorm (vlasovMeasure f 0) Q =
      Real.sqrt (kernelHSSq (vlasovMeasure f 0) Q) := by
    unfold kernelHSNorm
    rw [kernelHSNormSq_eq_iterated Q hKernelHS]
    rfl
  calc hsNorm (P_R (D.ops.Ud N) s t' - P_R (D.ops.Ud N) s t) hHS
      ≤ kernelHSNorm (vlasovMeasure f 0) Q :=
        hsNorm_le_kernelHSNorm_of_representsIntegralOperator hKernelHS hrep hHS
    _ = Real.sqrt (kernelHSSq (vlasovMeasure f 0) Q) := hsqrt_eq
    _ ≤ Real.sqrt (Mrow ^ 2) := Real.sqrt_le_sqrt hHSSq_le
    _ = Mrow := Real.sqrt_sq hMrow0

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

end RieszChaos.ProofsB
