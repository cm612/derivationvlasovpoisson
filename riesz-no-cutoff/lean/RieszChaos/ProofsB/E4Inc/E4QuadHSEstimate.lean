module

public import RieszChaos.ProofsB.E4Inc.E4IncQuadraticSub
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalKernelFacts
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.E4Inc.E4IncForceRowL2
public import RieszChaos.ProofsB.E4Inc.E4IncConditionedPairCore
public import RieszChaos.ProofsB.M2TruncatedQuadraticAvg
public import RieszChaos.ProofsB.E4Inc.E4IncIncrementDecomp
public import RieszChaos.ProofsB.E4Inc.E4QuadBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma kernelHSSq_nonneg (μ : Measure Phase) (P : Phase → Phase → ℝ) :
    0 ≤ kernelHSSq μ P := by
  unfold kernelHSSq
  exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _

lemma measurable_transposedKernel {Q : Phase → Phase → ℝ}
    (hQm : Measurable (Function.uncurry Q)) :
    Measurable (Function.uncurry (transposedKernel Q)) := by
  have h := hQm.comp measurable_swap
  convert h using 1
  funext p
  rfl

/-- **Hilbert–Schmidt norm of a kernel composition.**  For bounded measurable
kernels `P,Q` on a probability space,
`‖P ∘ Q‖_HS² ≤ ‖P‖_HS² · ‖Q‖_HS²`. -/
theorem kernelHSSq_kernelComposition_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ) :
    kernelHSSq μ (kernelComposition μ P Q) ≤
      kernelHSSq μ P * kernelHSSq μ Q := by
  classical
  haveI hprod : IsProbabilityMeasure (μ.prod μ) := inferInstance
  let H : Phase → Phase → ℝ := kernelComposition μ P Q
  have hHm : Measurable (Function.uncurry H) := by
    have h := measurable_kernelComposition (μ := μ) hPm hQm
    simpa only [H] using h
  have hHbd : ∀ z z', |H z z'| ≤ CP * CQ := by
    intro z z'
    simpa only [H] using
      abs_kernelComposition_le (μ := μ) hPm hQm hCP0 hCQ0 hPb hQb z z'
  -- product integrability of the three square kernels
  have hP2_int : Integrable (fun p : Phase × Phase => (P p.1 p.2) ^ 2)
      (μ.prod μ) := by
    refine integrable_bdd_prob (hPm.pow_const 2) (C := CP ^ 2) fun p => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hPb p.1 p.2) 2
  have hQ2_int : Integrable (fun p : Phase × Phase => (Q p.1 p.2) ^ 2)
      (μ.prod μ) := by
    refine integrable_bdd_prob (hQm.pow_const 2) (C := CQ ^ 2) fun p => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb p.1 p.2) 2
  have hH2_int : Integrable (fun p : Phase × Phase => (H p.1 p.2) ^ 2)
      (μ.prod μ) := by
    refine integrable_bdd_prob (hHm.pow_const 2) (C := (CP * CQ) ^ 2) fun p => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hHbd p.1 p.2) 2
  let A : Phase → ℝ := fun z => ∫ w : Phase, (P z w) ^ 2 ∂μ
  let B : Phase → ℝ := fun z' => ∫ w : Phase, (Q w z') ^ 2 ∂μ
  have hP2_meas : Measurable (fun p : Phase × Phase => (P p.1 p.2) ^ 2) := by
    have h := hPm.pow_const 2
    convert h using 1
    funext p
    rfl
  have hQswap_meas : Measurable (fun p : Phase × Phase => (Q p.2 p.1) ^ 2) := by
    have h := (hQm.comp measurable_swap).pow_const 2
    convert h using 1
    funext p
    rfl
  have hAmeas : Measurable A := by
    dsimp [A]
    exact (hP2_meas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hBmeas : Measurable B := by
    dsimp [B]
    exact (hQswap_meas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hA0 : ∀ z, 0 ≤ A z := fun z =>
    integral_nonneg fun w => sq_nonneg _
  have hB0 : ∀ z', 0 ≤ B z' := fun z' =>
    integral_nonneg fun w => sq_nonneg _
  have hAbd : ∀ z, |A z| ≤ CP ^ 2 := by
    intro z
    rw [abs_of_nonneg (hA0 z)]
    have hslice : Integrable (fun w : Phase => (P z w) ^ 2) μ := by
      refine integrable_bdd_prob
        ((hPm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
        (C := CP ^ 2) fun w => ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hPb z w) 2
    calc A z ≤ ∫ _w : Phase, CP ^ 2 ∂μ :=
          integral_mono hslice (integrable_const _) fun w => ?_
      _ = CP ^ 2 := by rw [integral_const, probReal_univ]; simp
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hPb z w) 2
  have hBbd : ∀ z', |B z'| ≤ CQ ^ 2 := by
    intro z'
    rw [abs_of_nonneg (hB0 z')]
    have hslice : Integrable (fun w : Phase => (Q w z') ^ 2) μ := by
      refine integrable_bdd_prob
        ((hQm.comp (measurable_id.prodMk measurable_const)).pow_const 2)
        (C := CQ ^ 2) fun w => ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hQb w z') 2
    calc B z' ≤ ∫ _w : Phase, CQ ^ 2 ∂μ :=
          integral_mono hslice (integrable_const _) fun w => ?_
      _ = CQ ^ 2 := by rw [integral_const, probReal_univ]; simp
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hQb w z') 2
  have hAint : Integrable A μ :=
    integrable_bdd_prob hAmeas (C := CP ^ 2) fun z => hAbd z
  have hBint : Integrable B μ :=
    integrable_bdd_prob hBmeas (C := CQ ^ 2) fun z' => hBbd z'
  have hABint : Integrable (fun p : Phase × Phase => A p.1 * B p.2) (μ.prod μ) := by
    refine integrable_bdd_prob
      ((hAmeas.comp measurable_fst).mul (hBmeas.comp measurable_snd))
      (C := CP ^ 2 * CQ ^ 2) fun p => ?_
    rw [abs_mul]
    exact mul_le_mul (hAbd p.1) (hBbd p.2) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hAbd p.1))
  -- pointwise Cauchy–Schwarz in the intermediate variable
  have hpt : ∀ z z' : Phase, (H z z') ^ 2 ≤ A z * B z' := by
    intro z z'
    have hPslice_m : AEMeasurable (fun w : Phase => P z w) μ :=
      ((hPm.comp (measurable_const.prodMk measurable_id))).aemeasurable
    have hQslice_m : AEMeasurable (fun w : Phase => Q w z') μ :=
      ((hQm.comp (measurable_id.prodMk measurable_const))).aemeasurable
    have hP2slice : Integrable (fun w : Phase => (P z w) ^ 2) μ := by
      refine integrable_bdd_prob
        ((hPm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
        (C := CP ^ 2) fun w => ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hPb z w) 2
    have hQ2slice : Integrable (fun w : Phase => (Q w z') ^ 2) μ := by
      refine integrable_bdd_prob
        ((hQm.comp (measurable_id.prodMk measurable_const)).pow_const 2)
        (C := CQ ^ 2) fun w => ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hQb w z') 2
    have hCS := RieszChaos.ProofsB.SoftGrad.real_abs_integral_mul_le
      (μ := μ) hPslice_m hQslice_m hP2slice hQ2slice
    have hH_abs : |H z z'| ≤ Real.sqrt (A z) * Real.sqrt (B z') := by
      simpa only [H, A, B, kernelComposition] using hCS
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hH_abs 2
    have hpow : (Real.sqrt (A z) * Real.sqrt (B z')) ^ 2 = A z * B z' := by
      rw [mul_pow, Real.sq_sqrt (hA0 z), Real.sq_sqrt (hB0 z')]
    rw [sq_abs] at hsq
    exact hsq.trans_eq hpow
  -- integrate
  have hHprod : kernelHSSq μ H =
      ∫ p : Phase × Phase, (H p.1 p.2) ^ 2 ∂(μ.prod μ) :=
    (integral_prod (fun p : Phase × Phase => (H p.1 p.2) ^ 2) hH2_int).symm
  have hmono : ∫ p : Phase × Phase, (H p.1 p.2) ^ 2 ∂(μ.prod μ) ≤
      ∫ p : Phase × Phase, A p.1 * B p.2 ∂(μ.prod μ) :=
    integral_mono hH2_int hABint (fun p => hpt p.1 p.2)
  have hfactor : ∫ p : Phase × Phase, A p.1 * B p.2 ∂(μ.prod μ) =
      (∫ z : Phase, A z ∂μ) * (∫ z' : Phase, B z' ∂μ) :=
    integral_prod_mul A B
  have hA_val : ∫ z : Phase, A z ∂μ = kernelHSSq μ P := rfl
  have hB_val : ∫ z' : Phase, B z' ∂μ = kernelHSSq μ Q := by
    dsimp [B]
    calc ∫ z' : Phase, ∫ w : Phase, (Q w z') ^ 2 ∂μ ∂μ
        = ∫ p : Phase × Phase, (Q p.1 p.2) ^ 2 ∂(μ.prod μ) :=
          (integral_prod_symm (fun p : Phase × Phase => (Q p.1 p.2) ^ 2) hQ2_int).symm
      _ = kernelHSSq μ Q :=
          integral_prod (fun p : Phase × Phase => (Q p.1 p.2) ^ 2) hQ2_int
  calc kernelHSSq μ H
      = ∫ p : Phase × Phase, (H p.1 p.2) ^ 2 ∂(μ.prod μ) := hHprod
    _ ≤ ∫ p : Phase × Phase, A p.1 * B p.2 ∂(μ.prod μ) := hmono
    _ = (∫ z : Phase, A z ∂μ) * (∫ z' : Phase, B z' ∂μ) := hfactor
    _ = kernelHSSq μ P * kernelHSSq μ Q := by rw [hA_val, hB_val]

/-- Hilbert–Schmidt norm is invariant under transposition. -/
lemma kernelHSSq_transposedKernel {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q))
    {CQ : ℝ} (hQb : ∀ x y : Phase, |Q x y| ≤ CQ) :
    kernelHSSq μ (transposedKernel Q) = kernelHSSq μ Q := by
  have hQ2_int : Integrable (fun p : Phase × Phase => (Q p.1 p.2) ^ 2)
      (μ.prod μ) := by
    refine integrable_bdd_prob (hQm.pow_const 2) (C := CQ ^ 2) fun p => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb p.1 p.2) 2
  have hQswap : Integrable (fun p : Phase × Phase => (Q p.2 p.1) ^ 2)
      (μ.prod μ) := by
    have hm : Measurable (fun p : Phase × Phase => (Q p.2 p.1) ^ 2) := by
      have hswap : Measurable (Function.uncurry (fun x y : Phase => Q y x)) :=
        hQm.comp measurable_swap
      exact hswap.pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable (CQ ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb p.2 p.1) 2
  have hL : kernelHSSq μ (transposedKernel Q) =
      ∫ p : Phase × Phase, (Q p.2 p.1) ^ 2 ∂(μ.prod μ) := by
    unfold kernelHSSq transposedKernel
    exact (integral_prod (fun p : Phase × Phase => (Q p.2 p.1) ^ 2) hQswap).symm
  have hR : kernelHSSq μ Q =
      ∫ p : Phase × Phase, (Q p.1 p.2) ^ 2 ∂(μ.prod μ) :=
    (integral_prod (fun p : Phase × Phase => (Q p.1 p.2) ^ 2) hQ2_int).symm
  rw [hL, hR]
  have hsym := integral_prod_symm (fun p : Phase × Phase => (Q p.1 p.2) ^ 2) hQ2_int
  exact (integral_prod (fun p : Phase × Phase => (Q p.2 p.1) ^ 2) hQswap).trans hsym.symm

/-- `‖P + P^T‖_HS² ≤ 4 ‖P‖_HS²` for a bounded measurable kernel `P`. -/
lemma kernelHSSq_add_transpose_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    {CP : ℝ} (hPb : ∀ x y : Phase, |P x y| ≤ CP) :
    kernelHSSq μ (fun x y : Phase => P x y + P y x) ≤
      4 * kernelHSSq μ P := by
  have hP2_int : Integrable (fun p : Phase × Phase => (P p.1 p.2) ^ 2)
      (μ.prod μ) := by
    refine integrable_bdd_prob (hPm.pow_const 2) (C := CP ^ 2) fun p => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hPb p.1 p.2) 2
  have hPswap_int : Integrable (fun p : Phase × Phase => (P p.2 p.1) ^ 2)
      (μ.prod μ) := by
    have hm : Measurable (fun p : Phase × Phase => (P p.2 p.1) ^ 2) := by
      have hswap : Measurable (Function.uncurry (fun x y : Phase => P y x)) :=
        hPm.comp measurable_swap
      exact hswap.pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable (CP ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hPb p.2 p.1) 2
  have hSmeas : Measurable (fun p : Phase × Phase => P p.1 p.2 + P p.2 p.1) := by
    have hswap : Measurable (Function.uncurry (fun x y : Phase => P y x)) :=
      hPm.comp measurable_swap
    exact hPm.add hswap
  have hS2_int : Integrable (fun p : Phase × Phase => (P p.1 p.2 + P p.2 p.1) ^ 2)
      (μ.prod μ) := by
    refine integrable_bdd_prob (hSmeas.pow_const 2) (C := (2 * CP) ^ 2) fun p => ?_
    have hb : |P p.1 p.2 + P p.2 p.1| ≤ 2 * CP := by
      refine (abs_add_le _ _).trans ?_
      have := hPb p.1 p.2
      have := hPb p.2 p.1
      linarith [abs_nonneg (P p.1 p.2), abs_nonneg (P p.2 p.1)]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hmono : ∫ p : Phase × Phase, (P p.1 p.2 + P p.2 p.1) ^ 2 ∂(μ.prod μ) ≤
      ∫ p : Phase × Phase,
        (2 * (P p.1 p.2) ^ 2 + 2 * (P p.2 p.1) ^ 2) ∂(μ.prod μ) := by
    refine integral_mono hS2_int ((hP2_int.const_mul 2).add (hPswap_int.const_mul 2))
      fun p => ?_
    nlinarith [sq_nonneg (P p.1 p.2 - P p.2 p.1)]
  have hR_int : Integrable (fun p : Phase × Phase =>
      2 * (P p.1 p.2) ^ 2 + 2 * (P p.2 p.1) ^ 2) (μ.prod μ) :=
    (hP2_int.const_mul 2).add (hPswap_int.const_mul 2)
  have hval : ∫ p : Phase × Phase,
      2 * (P p.1 p.2) ^ 2 + 2 * (P p.2 p.1) ^ 2 ∂(μ.prod μ) =
      4 * kernelHSSq μ P := by
    rw [integral_add (hP2_int.const_mul 2) (hPswap_int.const_mul 2),
      integral_const_mul, integral_const_mul]
    have h1 : ∫ p : Phase × Phase, (P p.1 p.2) ^ 2 ∂(μ.prod μ) =
        kernelHSSq μ P := by
      unfold kernelHSSq
      exact integral_prod (fun p : Phase × Phase => (P p.1 p.2) ^ 2) hP2_int
    have h2 : ∫ p : Phase × Phase, (P p.2 p.1) ^ 2 ∂(μ.prod μ) =
        kernelHSSq μ P := by
      have ht := kernelHSSq_transposedKernel (μ := μ) hPm hPb
      have hL : kernelHSSq μ (transposedKernel P) =
          ∫ p : Phase × Phase, (P p.2 p.1) ^ 2 ∂(μ.prod μ) := by
        unfold kernelHSSq transposedKernel
        exact (integral_prod (fun p : Phase × Phase => (P p.2 p.1) ^ 2) hPswap_int).symm
      rw [← hL, ht]
    rw [h1, h2]
    ring
  have hL : kernelHSSq μ (fun x y : Phase => P x y + P y x) =
      ∫ p : Phase × Phase, (P p.1 p.2 + P p.2 p.1) ^ 2 ∂(μ.prod μ) :=
    (integral_prod (fun p : Phase × Phase => (P p.1 p.2 + P p.2 p.1) ^ 2) hS2_int).symm
  rw [hL]
  exact hmono.trans_eq hval

/-- **Quadratic pair-average estimate.**  If `Q` and `T` are bounded,
measurable, separately centred kernels (`Q` symmetric), then the empirical
pair average of `Q^T ∘ T + T^T ∘ Q` has squared `L²` norm at most
`4 ‖Q‖_HS² ‖T‖_HS²`. -/
theorem pairKernelAverage_compSym_sq_le {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q T : Phase → Phase → ℝ}
    (hQm : Measurable (Function.uncurry Q)) (hTm : Measurable (Function.uncurry T))
    {CQ CT : ℝ} (hCQ0 : 0 ≤ CQ) (hCT0 : 0 ≤ CT)
    (hQb : ∀ x y : Phase, |Q x y| ≤ CQ) (hTb : ∀ x y : Phase, |T x y| ≤ CT)
    (hQsym : IsPointwiseSymmetricKernel Q)
    (hQcent : IsSeparatelyCentredKernel μ Q)
    (hTcent : IsSeparatelyCentredKernel μ T)
    {Q2 T2 : ℝ} (hQ20 : 0 ≤ Q2) (hT20 : 0 ≤ T2)
    (hQ2 : kernelHSSq μ Q ≤ Q2) (hT2 : kernelHSSq μ T ≤ T2) :
    ∫ W : Fin N → Phase,
      (pairKernelAverage
        (fun x y : Phase =>
          kernelComposition μ (transposedKernel Q) T x y +
            kernelComposition μ (transposedKernel T) Q x y) W) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      4 * Q2 * T2 := by
  classical
  let P : Phase → Phase → ℝ := kernelComposition μ (transposedKernel Q) T
  have hQtm : Measurable (Function.uncurry (transposedKernel Q)) :=
    measurable_transposedKernel hQm
  have hQtb : ∀ x y : Phase, |transposedKernel Q x y| ≤ CQ :=
    fun x y => hQb y x
  have hQttcent : IsSeparatelyCentredKernel μ (transposedKernel Q) :=
    isSeparatelyCentred_transposedKernel hQcent
  have hPm : Measurable (Function.uncurry P) := by
    have h := measurable_kernelComposition (μ := μ) hQtm hTm
    simpa only [P] using h
  have hPb : ∀ z z' : Phase, |P z z'| ≤ CQ * CT := by
    intro z z'
    simpa only [P] using
      abs_kernelComposition_le (μ := μ) hQtm hTm hCQ0 hCT0 hQtb hTb z z'
  have hCP0 : 0 ≤ CQ * CT := mul_nonneg hCQ0 hCT0
  have hPcent : IsSeparatelyCentredKernel μ P := by
    simpa only [P] using
      isSeparatelyCentred_kernelComposition (μ := μ) hQtm hTm hCQ0 hCT0
        hQtb hTb hQttcent hTcent
  have hPswap_m : Measurable (Function.uncurry (transposedKernel P)) :=
    measurable_transposedKernel hPm
  have hPswap_b : ∀ x y : Phase, |transposedKernel P x y| ≤ CQ * CT :=
    fun x y => hPb y x
  have hPswap_cent : IsSeparatelyCentredKernel μ (transposedKernel P) :=
    isSeparatelyCentred_transposedKernel hPcent
  let S : Phase → Phase → ℝ := fun x y => P x y + P y x
  have hScentK : IsSeparatelyCentredKernel μ S := by
    have h := isSeparatelyCentred_add_kernel (μ := μ) hPm hPswap_m hCP0 hCP0
        hPb hPswap_b hPcent hPswap_cent
    simpa only [S, transposedKernel] using h
  have hScent : IsSeparatelyCentred μ S := hScentK
  have hSsym : IsPointwiseSymmetricKernel S := by
    intro x y
    simp only [S]
    rw [add_comm]
  have hSbd : ∀ z z', |S z z'| ≤ 2 * (CQ * CT) := by
    intro z z'
    refine (abs_add_le _ _).trans ?_
    have h1 := hPb z z'
    have h2 := hPb z' z
    linarith [abs_nonneg (P z z'), abs_nonneg (P z' z)]
  have hSmeas : Measurable (Function.uncurry S) := by
    have h := hPm.add hPswap_m
    convert h using 1
    funext p
    rfl
  have hfun : (fun x y : Phase =>
      kernelComposition μ (transposedKernel Q) T x y +
        kernelComposition μ (transposedKernel T) Q x y) = S := by
    funext x y
    simp only [S, P]
    congr 1
    unfold kernelComposition transposedKernel
    apply integral_congr_ae
    filter_upwards with w
    ring
  have hS := pairKernelAverage_sq_integral_le_kernelHSSq (N := N) hN
    (μ := μ) (P := S) hSmeas ⟨2 * (CQ * CT), by positivity, hSbd⟩ hSsym hScent
  have hHS_S : kernelHSSq μ S ≤ 4 * kernelHSSq μ P := by
    simpa only [S] using kernelHSSq_add_transpose_le (μ := μ) hPm hPb
  have hHS_P : kernelHSSq μ P ≤ kernelHSSq μ Q * kernelHSSq μ T := by
    have hcomp := kernelHSSq_kernelComposition_le (μ := μ) hQtm hTm hCQ0 hCT0 hQtb hTb
    have hQt := kernelHSSq_transposedKernel (μ := μ) hQm hQb
    calc kernelHSSq μ P
        ≤ kernelHSSq μ (transposedKernel Q) * kernelHSSq μ T := by
          simpa only [P] using hcomp
      _ = kernelHSSq μ Q * kernelHSSq μ T := by rw [hQt]
  have hHSQ0 : 0 ≤ kernelHSSq μ Q := kernelHSSq_nonneg μ Q
  have hHST0 : 0 ≤ kernelHSSq μ T := kernelHSSq_nonneg μ T
  have hprod_le : kernelHSSq μ Q * kernelHSSq μ T ≤ Q2 * T2 :=
    mul_le_mul hQ2 hT2 hHST0 hQ20
  calc ∫ W : Fin N → Phase,
        (pairKernelAverage
          (fun x y : Phase =>
            kernelComposition μ (transposedKernel Q) T x y +
              kernelComposition μ (transposedKernel T) Q x y) W) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ W : Fin N → Phase, (pairKernelAverage S W) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ) := by rw [hfun]
    _ ≤ kernelHSSq μ S := hS
    _ ≤ 4 * kernelHSSq μ P := hHS_S
    _ ≤ 4 * (kernelHSSq μ Q * kernelHSSq μ T) := by linarith
    _ ≤ 4 * (Q2 * T2) := by linarith
    _ = 4 * Q2 * T2 := by ring

/-- Integrability of the squared pair average of the symmetrised
composition `Q^T ∘ T + T^T ∘ Q`, used to justify the elementary `(cX-Y)²`
estimate. -/
lemma integrable_pairKernelAverage_compSym_sq {N : ℕ}
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q T : Phase → Phase → ℝ}
    (hQm : Measurable (Function.uncurry Q)) (hTm : Measurable (Function.uncurry T))
    {CQ CT : ℝ} (hCQ0 : 0 ≤ CQ) (hCT0 : 0 ≤ CT)
    (hQb : ∀ x y : Phase, |Q x y| ≤ CQ) (hTb : ∀ x y : Phase, |T x y| ≤ CT) :
    Integrable
      (fun W : Fin N → Phase =>
        (pairKernelAverage
          (fun x y : Phase =>
            kernelComposition μ (transposedKernel Q) T x y +
              kernelComposition μ (transposedKernel T) Q x y) W) ^ 2)
      (Measure.pi fun _ : Fin N => μ) := by
  have hQtm : Measurable (Function.uncurry (transposedKernel Q)) :=
    measurable_transposedKernel hQm
  have hTtm : Measurable (Function.uncurry (transposedKernel T)) :=
    measurable_transposedKernel hTm
  have hPm := measurable_kernelComposition (μ := μ) hQtm hTm
  have hPtm := measurable_kernelComposition (μ := μ) hTtm hQm
  have hSm : Measurable (Function.uncurry
      (fun x y : Phase =>
        kernelComposition μ (transposedKernel Q) T x y +
          kernelComposition μ (transposedKernel T) Q x y)) := by
    have h := hPm.add hPtm
    convert h using 1
    funext p
    rfl
  have hQtb : ∀ x y : Phase, |transposedKernel Q x y| ≤ CQ := fun x y => hQb y x
  have hTtb : ∀ x y : Phase, |transposedKernel T x y| ≤ CT := fun x y => hTb y x
  refine integrable_pairKernelAverage_sq (μ := μ) hSm
    ⟨2 * (CQ * CT), by positivity, ?_⟩
  intro x y
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_kernelComposition_le (μ := μ) hQtm hTm hCQ0 hCT0 hQtb hTb x y
  have h2 := abs_kernelComposition_le (μ := μ) hTtm hQm hCT0 hCQ0 hTtb hQb x y
  have h2' : |kernelComposition μ (transposedKernel T) Q x y| ≤ CQ * CT := by
    simpa only [mul_comm] using h2
  linarith [abs_nonneg (kernelComposition μ (transposedKernel Q) T x y),
    abs_nonneg (kernelComposition μ (transposedKernel T) Q x y)]

end RieszChaos.ProofsB.E4Inc
