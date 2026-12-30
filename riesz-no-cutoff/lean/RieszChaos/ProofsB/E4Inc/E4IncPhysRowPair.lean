module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPairCore

public import RieszChaos.ProofsB.E4Inc.E4IncPhysBounds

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

lemma real_abs_integral_mul_le_gen {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ}
    (hfm : AEMeasurable f μ) (hgm : AEMeasurable g μ)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ)
    (hg2 : Integrable (fun x => (g x) ^ 2) μ) :
    |∫ x : X, f x * g x ∂μ| ≤
      Real.sqrt (∫ x : X, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x : X, (g x) ^ 2 ∂μ) := by
  have hCS := RieszChaos.ProofsB.lintegral_mul_le_sqrt (μ := μ)
    (f := fun x => |f x|) (g := fun x => |g x|)
    (fun x => abs_nonneg _) (fun x => abs_nonneg _)
    hfm.abs hgm.abs
  have hf_lint : ∫⁻ x : X, ENNReal.ofReal (|f x| ^ 2) ∂μ =
      ENNReal.ofReal (∫ x : X, (f x) ^ 2 ∂μ) := by
    have hEq : (fun x : X => ENNReal.ofReal (|f x| ^ 2)) =
        fun x : X => ENNReal.ofReal ((f x) ^ 2) := by
      funext x; rw [sq_abs]
    rw [hEq]
    exact (ofReal_integral_eq_lintegral_ofReal hf2
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  have hg_lint : ∫⁻ x : X, ENNReal.ofReal (|g x| ^ 2) ∂μ =
      ENNReal.ofReal (∫ x : X, (g x) ^ 2 ∂μ) := by
    have hEq : (fun x : X => ENNReal.ofReal (|g x| ^ 2)) =
        fun x : X => ENNReal.ofReal ((g x) ^ 2) := by
      funext x; rw [sq_abs]
    rw [hEq]
    exact (ofReal_integral_eq_lintegral_ofReal hg2
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  rw [hf_lint, hg_lint] at hCS
  have hfg_int : Integrable (fun x : X => |f x * g x|) μ := by
    have hmaj : Integrable (fun x : X => (f x) ^ 2 + (g x) ^ 2) μ := hf2.add hg2
    have hmeas : AEStronglyMeasurable (fun x : X => |f x * g x|) μ :=
      (hfm.mul hgm).abs.aestronglyMeasurable
    refine Integrable.mono' (hmaj.const_mul (1 / 2)) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_abs]
    have e : |f x * g x| = |f x| * |g x| := abs_mul _ _
    rw [e]
    have hsqf : |f x| ^ 2 = f x ^ 2 := sq_abs _
    have hsqg : |g x| ^ 2 = g x ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|f x| - |g x|), abs_nonneg (f x), abs_nonneg (g x)]
  have habs_eq : ∫⁻ x : X, ENNReal.ofReal (|f x| * |g x|) ∂μ =
      ENNReal.ofReal (∫ x : X, |f x * g x| ∂μ) := by
    have hfun : (fun x : X => ENNReal.ofReal (|f x| * |g x|)) =
        fun x : X => ENNReal.ofReal |f x * g x| := by
      funext x; rw [abs_mul]
    rw [hfun]
    exact (ofReal_integral_eq_lintegral_ofReal hfg_int
      (Filter.Eventually.of_forall fun x => abs_nonneg _)).symm
  have hreal : ∫ x : X, |f x * g x| ∂μ ≤
      Real.sqrt (∫ x : X, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x : X, (g x) ^ 2 ∂μ) := by
    have h := hCS
    rw [habs_eq] at h
    set A : ℝ := ∫ x : X, (f x) ^ 2 ∂μ with hAdef
    set B : ℝ := ∫ x : X, (g x) ^ 2 ∂μ with hBdef
    have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
    have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
    have hsqrA : (ENNReal.ofReal A) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt A) := by
      rw [Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num)
    have hsqrB : (ENNReal.ofReal B) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt B) := by
      rw [Real.sqrt_eq_rpow]
      exact ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num)
    have hmul_ofReal : ENNReal.ofReal (Real.sqrt A * Real.sqrt B) =
        ENNReal.ofReal (Real.sqrt A) * ENNReal.ofReal (Real.sqrt B) :=
      ENNReal.ofReal_mul (Real.sqrt_nonneg A)
    rw [hsqrA, hsqrB, ← hmul_ofReal] at h
    have hA0' : 0 ≤ ∫ x : X, |f x * g x| ∂μ := integral_nonneg fun x => abs_nonneg _
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal hA0',
      ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))] at hto
    exact hto
  have h2_nonneg : 0 ≤ Real.sqrt (∫ x : X, (f x) ^ 2 ∂μ) *
      Real.sqrt (∫ x : X, (g x) ^ 2 ∂μ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc |∫ x : X, f x * g x ∂μ|
      ≤ ∫ x : X, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := hreal

/-- Cauchy–Schwarz bound for the `kernelPairing` of `qKernelD` against the
pulled-back regularised kernel, in terms of the squared norms of the two
kernels. -/
theorem kernelPairing_qKernelD_sq_le
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {a C : ℝ} (ha : 0 < a) (hC0 : 0 ≤ C)
    (hC : ∫ p : Phase × Phase,
        (regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2) ^ 2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C) :
    (kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
        (regularisedPulledBackKernel 2 χ a f D.Φ s)) ^ 2 ≤
      (∫ p : Phase × Phase,
          (qKernelD D N s t t' p.1 p.2) ^ 2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) * C := by
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  haveI hprobProd : IsProbabilityMeasure
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := inferInstance
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bs, hBs0, hBs⟩ := ecm1_score_bound hf
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  let Cb : ℝ := 2 * CP / softCutoffScale σ N
  have hCb0 : 0 ≤ Cb := div_nonneg (mul_nonneg (by norm_num) hCP0) hd0.le
  have hQcont : Continuous (fun p : Phase × Phase =>
      qKernelD D N s t t' p.1 p.2) :=
    (qKernelD_contDiff_phase D (N := N) hs ht ht').continuous
  have hQm : Measurable (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) :=
    hQcont.measurable
  have hQb : ∀ z z' : Phase, |qKernelD D N s t t' z z'| ≤ Cb := by
    intro z z'
    have h1 := hCP N hN s hs t' ht' z z'
    have h2 := hCP N hN s hs t ht z z'
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h1 h2
    change |qKernelD D N s t t' z z'| ≤
      |D.ops.Pkernel N s t' z z'| + |D.ops.Pkernel N s t z z'| at hsub
    have hCb_eq : Cb = CP * (softCutoffScale σ N)⁻¹ +
        CP * (softCutoffScale σ N)⁻¹ := by
      dsimp [Cb]
      rw [div_eq_mul_inv]
      ring
    linarith [hsub, h1, h2, hCb_eq]
  have hTm : Measurable (fun p : Phase × Phase =>
      regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2) :=
    measurable_regPulledBack_phys D hs ha.le
  have hTb : ∀ z z' : Phase,
      |regularisedPulledBackKernel 2 χ a f D.Φ s z z'| ≤ Bs * (2 * a ^ (-2 : ℝ)) := by
    intro z z'
    have hscore : ‖velocityScore f s (D.Φ s 0 z)‖ ≤ Bs := hBs s hs _
    have hF : ‖regularisedForceKernel 2 χ a f s (D.Φ s 0 z) (D.Φ s 0 z')‖ ≤
        2 * a ^ (-2 : ℝ) := regularisedForceKernel_norm_le D hs ha _ _
    have hlin : regularisedPulledBackKernel 2 χ a f D.Φ s z z' =
        inner ℝ (velocityScore f s (D.Φ s 0 z))
          (regularisedForceKernel 2 χ a f s (D.Φ s 0 z) (D.Φ s 0 z')) := rfl
    rw [hlin]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hscore hF (norm_nonneg _) hBs0)
  have hQ2int : Integrable (fun p : Phase × Phase =>
      (qKernelD D N s t t' p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine integrable_bdd_prob (hQm.pow_const 2) (C := Cb ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb p.1 p.2) 2
  have hT2int : Integrable (fun p : Phase × Phase =>
      (regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine integrable_bdd_prob (hTm.pow_const 2)
      (C := (Bs * (2 * a ^ (-2 : ℝ))) ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hTb p.1 p.2) 2
  let Kp : Phase × Phase → ℝ := fun p => qKernelD D N s t t' p.1 p.2
  let Tp : Phase × Phase → ℝ := fun p =>
    regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2
  have hCS := real_abs_integral_mul_le_gen
    (μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0))
    (f := Kp) (g := Tp) hQm.aemeasurable hTm.aemeasurable hQ2int hT2int
  have hprod_int : Integrable (fun p : Phase × Phase => Kp p * Tp p)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine integrable_bdd_prob (hQm.mul hTm)
      (C := Cb * (Bs * (2 * a ^ (-2 : ℝ)))) (fun p => ?_)
    rw [abs_mul]
    exact mul_le_mul (hQb p.1 p.2) (hTb p.1 p.2) (abs_nonneg _) hCb0
  have hpair_eq : kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
      (regularisedPulledBackKernel 2 χ a f D.Φ s) =
      ∫ p : Phase × Phase, Kp p * Tp p
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    unfold kernelPairing
    change (∫ z : Phase, ∫ z' : Phase,
        qKernelD D N s t t' z z' *
          regularisedPulledBackKernel 2 χ a f D.Φ s z z'
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) = _
    exact (integral_prod (fun p : Phase × Phase => Kp p * Tp p) hprod_int).symm
  have hQ2_nonneg : 0 ≤ ∫ p : Phase × Phase,
      (qKernelD D N s t t' p.1 p.2) ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    integral_nonneg fun _ => sq_nonneg _
  have hT2_nonneg : 0 ≤ ∫ p : Phase × Phase,
      (regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2) ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    integral_nonneg fun _ => sq_nonneg _
  have hT2_le : ∫ p : Phase × Phase,
      (regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2) ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C := hC
  have hsq_le : |∫ p : Phase × Phase, Kp p * Tp p
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))| ^ 2 ≤
      (∫ p : Phase × Phase, (qKernelD D N s t t' p.1 p.2) ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) * C := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hCS 2
    rw [mul_pow, Real.sq_sqrt hQ2_nonneg, Real.sq_sqrt hT2_nonneg] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left hT2_le hQ2_nonneg)
  rw [hpair_eq]
  exact ((sq_abs (∫ p : Phase × Phase, Kp p * Tp p
    ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))).symm).trans_le hsq_le



/-- The squared `L²` norm of the canonical difference kernel is bounded by
the square of its row supremum (via the physical representative and the
measure-preserving change of variables). -/
lemma qKernelD_sq_integral_le_rowSup
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {Mrow : ℝ}
    (hrow : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow) :
    ∫ p : Phase × Phase, (qKernelD D N s t t' p.1 p.2) ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ Mrow ^ 2 := by
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := e4_phys_prob D hs
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  let Cb : ℝ := 2 * CP / softCutoffScale σ N
  have hCb0 : 0 ≤ Cb := div_nonneg (mul_nonneg (by norm_num) hCP0) hd0.le
  have hQcont : Continuous (fun p : Phase × Phase =>
      qKernelD D N s t t' p.1 p.2) :=
    (qKernelD_contDiff_phase D (N := N) hs ht ht').continuous
  have hQb : ∀ z z' : Phase, |qKernelD D N s t t' z z'| ≤ Cb := by
    intro z z'
    have h1 := hCP N hN s hs t' ht' z z'
    have h2 := hCP N hN s hs t ht z z'
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h1 h2
    change |qKernelD D N s t t' z z'| ≤
      |D.ops.Pkernel N s t' z z'| + |D.ops.Pkernel N s t z z'| at hsub
    have hCb_eq : Cb = CP * (softCutoffScale σ N)⁻¹ +
        CP * (softCutoffScale σ N)⁻¹ := by
      dsimp [Cb]; rw [div_eq_mul_inv]; ring
    linarith [hsub, h1, h2, hCb_eq]
  let K : Phase → Phase → ℝ := qKernelD D N s t t'
  have hKm : Measurable (fun p : Phase × Phase => K p.1 p.2) := hQcont.measurable
  have hKint : Integrable (fun p : Phase × Phase => K p.1 p.2 ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine integrable_bdd_prob (hKm.pow_const 2) (C := Cb ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb p.1 p.2) 2
  have hiter0 : (∫ p : Phase × Phase, K p.1 p.2 ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) =
      ∫ w : Phase, (SoftGrad.rowL2 (vlasovMeasure f 0) K w) ^ 2
        ∂(vlasovMeasure f 0) := by
    rw [integral_prod (fun p : Phase × Phase => K p.1 p.2 ^ 2) hKint]
    apply integral_congr_ae
    filter_upwards with w
    exact (SoftGrad.rowL2_sq (vlasovMeasure f 0) K w).symm
  have hQint : Integrable (fun p : Phase × Phase =>
      (physIncrementKernel D N s t t' p.1 p.2) ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    have hQcd : ContDiff ℝ 1 (fun p : Phase × Phase =>
        physIncrementKernel D N s t t' p.1 p.2) :=
      physIncrementKernel_contDiff D hs ht ht'
    have hQm : Measurable (fun p : Phase × Phase =>
        physIncrementKernel D N s t t' p.1 p.2 ^ 2) :=
      (hQcd.continuous.measurable).pow_const 2
    refine integrable_bdd_prob hQm (C := Cb ^ 2) (fun p => ?_)
    have hQb' : |physIncrementKernel D N s t t' p.1 p.2| ≤ Cb := by
      have hsub := abs_sub (D.ops.Pkernel N s t' (D.Φ 0 s p.1) (D.Φ 0 s p.2))
        (D.ops.Pkernel N s t (D.Φ 0 s p.1) (D.Φ 0 s p.2))
      have h1 := hCP N hN s hs t' ht' (D.Φ 0 s p.1) (D.Φ 0 s p.2)
      have h2 := hCP N hN s hs t ht (D.Φ 0 s p.1) (D.Φ 0 s p.2)
      have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
      rw [hd] at h1 h2
      have hCb_eq : Cb = CP * (softCutoffScale σ N)⁻¹ +
          CP * (softCutoffScale σ N)⁻¹ := by
        dsimp [Cb]; rw [div_eq_mul_inv]; ring
      have : D.ops.Pkernel N s t' (D.Φ 0 s p.1) (D.Φ 0 s p.2) -
          D.ops.Pkernel N s t (D.Φ 0 s p.1) (D.Φ 0 s p.2) =
          physIncrementKernel D N s t t' p.1 p.2 := rfl
      rw [this] at hsub
      linarith [hsub, h1, h2, hCb_eq]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hQb' 2
  have hiterQ : (∫ p : Phase × Phase,
      (physIncrementKernel D N s t t' p.1 p.2) ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) =
      ∫ z : Phase, (SoftGrad.rowL2 (vlasovMeasure f s)
        (physIncrementKernel D N s t t') z) ^ 2 ∂(vlasovMeasure f s) := by
    rw [integral_prod (fun p : Phase × Phase =>
      (physIncrementKernel D N s t t' p.1 p.2) ^ 2) hQint]
    apply integral_congr_ae
    filter_upwards with z
    exact (SoftGrad.rowL2_sq (vlasovMeasure f s)
      (physIncrementKernel D N s t t') z).symm
  have hQbound := physIncrementKernel_sq_integral_le_rowSup D hN hs ht ht' hrow
  rw [hiterQ] at hQbound
  have hrowL2_cont : Continuous (fun w : Phase =>
      (SoftGrad.rowL2 (vlasovMeasure f 0) K w) ^ 2) :=
    (SoftGrad.continuous_rowL2_of_continuous_bounded hQcont hQb).pow 2
  have hmp := D.frame.pushes_measure_backward s hs
  have hmap : ∫ z : Phase, (SoftGrad.rowL2 (vlasovMeasure f s)
        (physIncrementKernel D N s t t') z) ^ 2 ∂(vlasovMeasure f s) =
      ∫ w : Phase, (SoftGrad.rowL2 (vlasovMeasure f 0) K w) ^ 2
        ∂(vlasovMeasure f 0) := by
    have hfun : (fun z : Phase => (SoftGrad.rowL2 (vlasovMeasure f s)
        (physIncrementKernel D N s t t') z) ^ 2) =
        fun z => (SoftGrad.rowL2 (vlasovMeasure f 0) K (D.Φ 0 s z)) ^ 2 := by
      funext z
      rw [rowL2_physIncrementKernel_eq D N hs ht ht' z]
    rw [hfun]
    have hmeas : AEStronglyMeasurable (fun w : Phase =>
        (SoftGrad.rowL2 (vlasovMeasure f 0) K w) ^ 2) (vlasovMeasure f 0) :=
      hrowL2_cont.measurable.aestronglyMeasurable
    have hmeas' : AEStronglyMeasurable (fun w : Phase =>
        (SoftGrad.rowL2 (vlasovMeasure f 0) K w) ^ 2)
        (Measure.map (D.Φ 0 s) (vlasovMeasure f s)) := by
      rwa [hmp.map_eq]
    have h1 := integral_map hmp.measurable.aemeasurable
      (μ := vlasovMeasure f s) (φ := fun z : Phase => D.Φ 0 s z)
      (f := fun w : Phase => (SoftGrad.rowL2 (vlasovMeasure f 0) K w) ^ 2) hmeas'
    rw [hmp.map_eq] at h1
    exact h1.symm
  rw [hiter0, ← hmap]
  exact hQbound


end RieszChaos.ProofsB.E4Inc
