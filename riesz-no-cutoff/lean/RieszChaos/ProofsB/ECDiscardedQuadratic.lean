module

public import RieszChaos.ProofsB.ExactCoulombIdentityReduction
public import RieszChaos.ProofsB.M2TruncatedQuadraticAvg
public import RieszChaos.ProofsB.M3QuadMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## General facts about `P Q + Q^* P` with a column-`L¹` bound on `Q` -/

section KernelAlgebra

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Integrability of `|Q|` on the product measure from a column `L¹` bound. -/
lemma integrable_abs_Q_prod
    {Q : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q))
    {CQ : ℝ} (hCQ0 : 0 ≤ CQ)
    (hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) μ ∧
        (∫ w : Phase, |Q w v| ∂μ) ≤ CQ) :
    Integrable (fun p : Phase × Phase => |Q p.1 p.2|) (μ.prod μ) := by
  have hmeas : AEStronglyMeasurable (fun p : Phase × Phase => |Q p.1 p.2|)
      (μ.prod μ) :=
    (continuous_abs.measurable.comp hQm).aestronglyMeasurable
  have hinner_int : ∀ᵐ v ∂μ, Integrable (fun w : Phase => |Q w v|) μ :=
    Filter.Eventually.of_forall fun v => (hQcol v).1
  have hswap_meas : Measurable (fun p : Phase × Phase => |Q p.2 p.1|) :=
    continuous_abs.measurable.comp (hQm.comp measurable_swap)
  have hswap : AEStronglyMeasurable (fun p : Phase × Phase => |Q p.2 p.1|)
      (μ.prod μ) := hswap_meas.aestronglyMeasurable
  have hout_meas : AEStronglyMeasurable (fun v : Phase =>
      ∫ w : Phase, |Q w v| ∂μ) μ :=
    hswap.integral_prod_right'
  have hout_int : Integrable (fun v : Phase => ∫ w : Phase, |Q w v| ∂μ) μ := by
    refine Integrable.of_bound hout_meas CQ (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    have hnn : 0 ≤ ∫ w : Phase, |Q w v| ∂μ := integral_nonneg fun w => abs_nonneg _
    rw [abs_of_nonneg hnn]
    exact (hQcol v).2
  have hmain := (integrable_prod_iff' hmeas).mpr ⟨hinner_int, by
    simpa [Real.norm_eq_abs] using hout_int⟩
  exact hmain

lemma integrable_CP_abs_Q_prod_swap
    {Q : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) μ ∧
        (∫ w : Phase, |Q w v| ∂μ) ≤ CQ) :
    Integrable (fun p : Phase × Phase => CP * |Q p.2 p.1|) (μ.prod μ) := by
  have h := (integrable_abs_Q_prod hQm hCQ0 hQcol).const_mul CP
  exact h.swap

/-- Bound of a kernel composition if the left kernel is bounded and the right
kernel has a column `L¹` bound. -/
lemma abs_kernelComposition_le_of_col_bound
    {P Q : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP)
    (hPb : ∀ z z' : Phase, |P z z'| ≤ CP)
    (hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) μ ∧
        (∫ w : Phase, |Q w v| ∂μ) ≤ CQ) :
    ∀ z z' : Phase, |kernelComposition μ P Q z z'| ≤ CP * CQ := by
  intro z z'
  have hPsec : Measurable (fun w : Phase => P z w) :=
    hPm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)
  have hQsec : Measurable (fun w : Phase => Q w z') :=
    hQm.comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Phase => z'))
  have hQabs : Integrable (fun w : Phase => |Q w z'|) μ := (hQcol z').1
  have hmaj : Integrable (fun w : Phase => CP * |Q w z'|) μ :=
    hQabs.const_mul CP
  have hprod_meas : Measurable (fun w : Phase => P z w * Q w z') :=
    hPsec.mul hQsec
  have hprod_int : Integrable (fun w : Phase => P z w * Q w z') μ := by
    refine Integrable.mono' hmaj hprod_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hPb z w) (abs_nonneg _)
  have hstep : |∫ w : Phase, P z w * Q w z' ∂μ| ≤
      ∫ w : Phase, |P z w * Q w z'| ∂μ :=
    abs_integral_le_integral_abs
  have hmono : (∫ w : Phase, |P z w * Q w z'| ∂μ) ≤
      ∫ w : Phase, CP * |Q w z'| ∂μ := by
    refine integral_mono hprod_int.abs hmaj fun w => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hPb z w) (abs_nonneg _)
  have hconst : (∫ w : Phase, CP * |Q w z'| ∂μ) =
      CP * ∫ w : Phase, |Q w z'| ∂μ := integral_const_mul _ _
  calc |kernelComposition μ P Q z z'|
      = |∫ w : Phase, P z w * Q w z' ∂μ| := rfl
    _ ≤ ∫ w : Phase, |P z w * Q w z'| ∂μ := hstep
    _ ≤ ∫ w : Phase, CP * |Q w z'| ∂μ := hmono
    _ = CP * ∫ w : Phase, |Q w z'| ∂μ := hconst
    _ ≤ CP * CQ := mul_le_mul_of_nonneg_left (hQcol z').2 hCP0

/-- When `P` is symmetric, the second composition `Q^* P` is the transposed
first composition `P Q`. -/
lemma kernelComposition_transposed_eq
    {P Q : Phase → Phase → ℝ} (hPsym : IsPointwiseSymmetricKernel P)
    (z z' : Phase) :
    kernelComposition μ (transposedKernel Q) P z z' =
      kernelComposition μ P Q z' z := by
  unfold kernelComposition transposedKernel
  congr 1
  funext w
  rw [hPsym z' w]
  ring

/-- `P Q` is separately centred when `P` is bounded, measurable, symmetric,
separately centred, and `Q` is separately centred with a column `L¹` bound. -/
lemma kernelComposition_separatelyCentred
    {P Q : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z' : Phase, |P z z'| ≤ CP)
    (hPsym : IsPointwiseSymmetricKernel P)
    (hPcen : IsSeparatelyCentredKernel μ P)
    (hQcen : IsSeparatelyCentredKernel μ Q)
    (hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) μ ∧
        (∫ w : Phase, |Q w v| ∂μ) ≤ CQ) :
    IsSeparatelyCentredKernel μ (kernelComposition μ P Q) := by
  constructor
  · -- first variable fixed, integrate the second
    intro z
    have hPsec : Measurable (fun w : Phase => P z w) :=
      hPm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)
    have hprod_int : Integrable (Function.uncurry (fun z' w : Phase =>
        P z w * Q w z')) (μ.prod μ) := by
      have hmaj : Integrable (fun p : Phase × Phase => CP * |Q p.2 p.1|)
          (μ.prod μ) := integrable_CP_abs_Q_prod_swap hQm hCP0 hCQ0 hQcol
      have hmeas : Measurable (Function.uncurry (fun z' w : Phase =>
          P z w * Q w z')) := by
        have h1 : Measurable (fun p : Phase × Phase => P z p.2) :=
          hPsec.comp measurable_snd
        have h2 : Measurable (fun p : Phase × Phase => Q p.2 p.1) :=
          hQm.comp (measurable_snd.prodMk measurable_fst)
        exact h1.mul h2
      refine Integrable.mono' hmaj hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hPb z p.2) (abs_nonneg _)
    have hswap := integral_integral_swap hprod_int
    calc ∫ z' : Phase, kernelComposition μ P Q z z' ∂μ
        = ∫ z' : Phase, (∫ w : Phase, P z w * Q w z' ∂μ) ∂μ := rfl
      _ = ∫ w : Phase, (∫ z' : Phase, P z w * Q w z' ∂μ) ∂μ := hswap
      _ = ∫ w : Phase, P z w * (∫ z' : Phase, Q w z' ∂μ) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
            exact integral_const_mul (P z w) (fun z' : Phase => Q w z')
      _ = 0 := by simp [hQcen.1]
  · -- second variable fixed, integrate the first
    intro z'
    have hprod_int : Integrable (Function.uncurry (fun z w : Phase =>
        P z w * Q w z')) (μ.prod μ) := by
      have hmaj : Integrable (fun p : Phase × Phase => CP * |Q p.2 z'|)
          (μ.prod μ) := ((hQcol z').1.const_mul CP).comp_snd μ
      have hmeas : Measurable (Function.uncurry (fun z w : Phase =>
          P z w * Q w z')) := by
        have h1 : Measurable (fun p : Phase × Phase => P p.1 p.2) := hPm
        have h2 : Measurable (fun p : Phase × Phase => Q p.2 z') :=
          hQm.comp (measurable_snd.prodMk (measurable_const : Measurable fun _ : Phase × Phase => z'))
        exact h1.mul h2
      refine Integrable.mono' hmaj hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hPb p.1 p.2) (abs_nonneg _)
    have hswap := integral_integral_swap hprod_int
    calc ∫ z : Phase, kernelComposition μ P Q z z' ∂μ
        = ∫ z : Phase, (∫ w : Phase, P z w * Q w z' ∂μ) ∂μ := rfl
      _ = ∫ w : Phase, (∫ z : Phase, P z w * Q w z' ∂μ) ∂μ := hswap
      _ = ∫ w : Phase, (∫ z : Phase, P z w ∂μ) * Q w z' ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
            exact integral_mul_const (Q w z') (fun z : Phase => P z w)
      _ = 0 := by simp [hPcen.2]

/-- `P Q + Q^* P` is pointwise symmetric when `P` is symmetric. -/
lemma quadraticKernel_symmetric
    {P Q : Phase → Phase → ℝ} (hPsym : IsPointwiseSymmetricKernel P)
    (z z' : Phase) :
    kernelComposition μ P Q z z' +
        kernelComposition μ (transposedKernel Q) P z z' =
      kernelComposition μ P Q z' z +
        kernelComposition μ (transposedKernel Q) P z' z := by
  rw [kernelComposition_transposed_eq (μ := μ) hPsym z z',
    kernelComposition_transposed_eq (μ := μ) hPsym z' z]
  ring

/-- Slices of `P Q` are integrable, given the column bound on `Q`. -/
lemma kernelComposition_integrable_left
    {P Q : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z' : Phase, |P z z'| ≤ CP)
    (hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) μ ∧
        (∫ w : Phase, |Q w v| ∂μ) ≤ CQ) :
    ∀ z' : Phase, Integrable (fun z : Phase => kernelComposition μ P Q z z') μ := by
  intro z'
  have hprod_int : Integrable (Function.uncurry (fun z w : Phase =>
      P z w * Q w z')) (μ.prod μ) := by
    have hmaj : Integrable (fun p : Phase × Phase => CP * |Q p.2 z'|)
        (μ.prod μ) := ((hQcol z').1.const_mul CP).comp_snd μ
    have hmeas : Measurable (Function.uncurry (fun z w : Phase =>
        P z w * Q w z')) := by
      have h1 : Measurable (fun p : Phase × Phase => P p.1 p.2) := hPm
      have h2 : Measurable (fun p : Phase × Phase => Q p.2 z') :=
        hQm.comp (measurable_snd.prodMk (measurable_const : Measurable fun _ : Phase × Phase => z'))
      exact h1.mul h2
    refine Integrable.mono' hmaj hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hPb p.1 p.2) (abs_nonneg _)
  have hslice := hprod_int.integral_prod_left
  simpa [kernelComposition, Function.uncurry] using hslice

lemma kernelComposition_integrable_right
    {P Q : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z' : Phase, |P z z'| ≤ CP)
    (hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) μ ∧
        (∫ w : Phase, |Q w v| ∂μ) ≤ CQ) :
    ∀ z : Phase, Integrable (fun z' : Phase => kernelComposition μ P Q z z') μ := by
  intro z
  have hPsec : Measurable (fun w : Phase => P z w) :=
    hPm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)
  have hprod_int : Integrable (Function.uncurry (fun z' w : Phase =>
      P z w * Q w z')) (μ.prod μ) := by
    have hmaj : Integrable (fun p : Phase × Phase => CP * |Q p.2 p.1|)
        (μ.prod μ) := integrable_CP_abs_Q_prod_swap hQm hCP0 hCQ0 hQcol
    have hmeas : Measurable (Function.uncurry (fun z' w : Phase =>
        P z w * Q w z')) := by
      have h1 : Measurable (fun p : Phase × Phase => P z p.2) :=
        hPsec.comp measurable_snd
      have h2 : Measurable (fun p : Phase × Phase => Q p.2 p.1) :=
        hQm.comp (measurable_snd.prodMk measurable_fst)
      exact h1.mul h2
    refine Integrable.mono' hmaj hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hPb z p.2) (abs_nonneg _)
  have hslice := hprod_int.integral_prod_left
  simpa [kernelComposition, Function.uncurry] using hslice

/-- `P Q + Q^* P` is separately centred under the column-`L¹` bound on `Q`. -/
lemma quadraticKernel_separatelyCentred
    {P Q : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z' : Phase, |P z z'| ≤ CP)
    (hPsym : IsPointwiseSymmetricKernel P)
    (hPcen : IsSeparatelyCentredKernel μ P)
    (hQcen : IsSeparatelyCentredKernel μ Q)
    (hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) μ ∧
        (∫ w : Phase, |Q w v| ∂μ) ≤ CQ) :
    IsSeparatelyCentredKernel μ
      (fun z z' => kernelComposition μ P Q z z' +
        kernelComposition μ (transposedKernel Q) P z z') := by
  have hC := kernelComposition_separatelyCentred hPm hQm hCP0 hCQ0 hPb hPsym hPcen hQcen hQcol
  have hIntR := kernelComposition_integrable_right (μ := μ) hPm hQm hCP0 hCQ0 hPb hQcol
  have hIntL := kernelComposition_integrable_left (μ := μ) hPm hQm hCP0 hCQ0 hPb hQcol
  constructor
  · intro z
    have hEq : (fun z' : Phase => kernelComposition μ P Q z z' +
        kernelComposition μ (transposedKernel Q) P z z') =
        fun z' : Phase => kernelComposition μ P Q z z' +
          kernelComposition μ P Q z' z := by
      funext z'
      rw [kernelComposition_transposed_eq (μ := μ) hPsym z z']
    rw [hEq, integral_add (hIntR z) (hIntL z), hC.1 z, hC.2 z, add_zero]
  · intro z'
    have hEq : (fun z : Phase => kernelComposition μ P Q z z' +
        kernelComposition μ (transposedKernel Q) P z z') =
        fun z : Phase => kernelComposition μ P Q z z' +
          kernelComposition μ P Q z' z := by
      funext z
      rw [kernelComposition_transposed_eq (μ := μ) hPsym z z']
    rw [hEq, integral_add (hIntL z') (hIntR z'), hC.2 z', hC.1 z', add_zero]

end KernelAlgebra

/-! ## The discarded quadratic pair-average `L¹` bound -/

/-- **`L¹(G_s)` bound for the discarded quadratic pair average**
(`ExactCoulombDiscardedQuadraticAvgBound` of `ExactCoulombIdentityReduction`).
The proof uses the coarse pointwise kernel bound `O(a/d)` and the second-moment
identity for centred symmetric kernels. -/
theorem exactCoulomb_discardedQuadraticAvgBound_proof
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (_hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombDiscardedQuadraticAvgBound D T := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  let Ctail : ℝ := ∫ u in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖
  have hCtail0 : 0 ≤ Ctail :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun u _ => norm_nonneg _)
  let Cconst : ℝ := 4 * (Cp * (Bψ * (Cρ * Ctail)))
  have hCconst0 : 0 ≤ Cconst := by
    dsimp [Cconst]
    have := hCtail0
    positivity
  refine ⟨Cconst, hCconst0, eventually_ge_atTop 2 |>.mono ?_⟩
  intro N hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  intro s hs t ht
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht.1, ht.2.trans hT⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hsT0
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hsT0 x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hsT0 z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hsT0
  let μ := vlasovMeasure f s
  let P : Phase → Phase → ℝ := fun z w =>
    D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)
  let Q : Phase → Phase → ℝ := exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s
  let A : Phase → Phase → ℝ := fun z z' =>
    kernelComposition μ P Q z z' + kernelComposition μ (transposedKernel Q) P z z'
  have hAdef : exactCoulombBackwardDiscardedQuadraticKernel D N s t = A := rfl
  -- measurability of P and Q
  have hPm : Measurable (Function.uncurry P) := by
    have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
      measurable_Pkernel_operator D.ops N hsT0 htT0
    have hΦm : Measurable (fun z : Phase => D.Φ 0 s z) :=
      (D.frame.pushes_measure_backward s hsT0).measurable
    have hmap : Measurable (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) :=
      (hΦm.comp measurable_fst).prodMk (hΦm.comp measurable_snd)
    exact hPpair.comp hmap
  have hQm : Measurable (Function.uncurry Q) := by
    have h1 := measurable_linearisedKernel_soft hf hsT0
    have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hsT0 ha.le
    exact h1.sub h2
  -- bounds
  let CP : ℝ := Cp / softCutoffScale σ N
  have hCP0 : 0 ≤ CP := div_nonneg hCp0 hd.le
  have hPb : ∀ z z', |P z z'| ≤ CP := by
    intro z z'
    have h := hCp N hN1 s hsT0 t htT0 (D.Φ 0 s z) (D.Φ 0 s z')
    simpa [CP, div_eq_mul_inv] using h
  have hPsym : IsPointwiseSymmetricKernel P := by
    intro z z'
    exact D.ops.Pkernel_symmetric N s hsT0 t htT0 _ _
  have hPken_m : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    measurable_Pkernel_operator D.ops N hsT0 htT0
  have hPken_b : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP := by
    intro z z'
    have h := hCp N hN1 s hsT0 t htT0 z z'
    simpa [CP, div_eq_mul_inv] using h
  have hPcen : IsSeparatelyCentredKernel μ P :=
    isSeparatelyCentred_pullback_backward (D := D) hsT0 hPken_m hCP0 hPken_b
      (D.ops.Pkernel_centred N s hsT0 t htT0)
  let CQ : ℝ := 2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))
  have hCQ0 : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (by norm_num)
      (mul_nonneg hBψ0 (mul_nonneg hCρ0 (tailBallR_nonneg _)))
  have hQcen : IsSeparatelyCentredKernel μ Q :=
    exactCoulomb_Qdisc_separatelyCentred D hN1 hsT0
  have hQcol : ∀ v : Phase,
      Integrable (fun w : Phase => |Q w v|) μ ∧
        (∫ w : Phase, |Q w v| ∂μ) ≤ CQ := by
    intro v
    have h := exactCoulomb_Qdisc_col_integrable_and_bound D hN1 hsT0 hCρ0 hρs
      hBψ0 hψs hρint v
    exact ⟨h.1.abs, by simpa [CQ, μ, Q] using h.2⟩
  -- symmetry, centring and a pointwise bound for A
  have hAsym : IsPointwiseSymmetricKernel A := by
    intro z z'
    exact quadraticKernel_symmetric (μ := μ) hPsym z z'
  have hAcentK : IsSeparatelyCentredKernel μ A :=
    quadraticKernel_separatelyCentred hPm hQm hCP0 hCQ0 hPb hPsym hPcen hQcen hQcol
  have hAcent : IsSeparatelyCentred μ A := hAcentK
  let Cker : ℝ := 2 * (CP * CQ)
  have hCker0 : 0 ≤ Cker := by
    dsimp [Cker]
    exact mul_nonneg (by norm_num) (mul_nonneg hCP0 hCQ0)
  have hAb : ∀ z z', |A z z'| ≤ Cker := by
    intro z z'
    have h1 := abs_kernelComposition_le_of_col_bound (μ := μ)
      hPm hQm hCP0 hPb hQcol z z'
    have h2 : |kernelComposition μ (transposedKernel Q) P z z'| ≤ CP * CQ := by
      rw [kernelComposition_transposed_eq (μ := μ) hPsym z z']
      exact abs_kernelComposition_le_of_col_bound (μ := μ)
        hPm hQm hCP0 hPb hQcol z' z
    calc |A z z'|
        = |kernelComposition μ P Q z z' + kernelComposition μ (transposedKernel Q) P z z'| := rfl
      _ ≤ |kernelComposition μ P Q z z'| +
            |kernelComposition μ (transposedKernel Q) P z z'| := abs_add_le _ _
      _ ≤ CP * CQ + CP * CQ := add_le_add h1 h2
      _ = Cker := by dsimp [Cker]; ring
  have hAmeas : Measurable (Function.uncurry A) := by
    have hcomp1 : Measurable (Function.uncurry (kernelComposition μ P Q)) :=
      measurable_kernelComposition (μ := μ) hPm hQm
    have hcomp2 : Measurable (Function.uncurry
        (kernelComposition μ (transposedKernel Q) P)) :=
      measurable_kernelComposition (μ := μ) (measurable_uncurry_transposed hQm) hPm
    exact hcomp1.add hcomp2
  -- second moment
  have hpl : productLaw f s N = Measure.pi fun _ : Fin N => μ := rfl
  have h2 := pairKernelAverage_sq_integral_le_kernelHSSq (N := N) hN1
    (μ := μ) (P := A) hAmeas ⟨Cker, hCker0, hAb⟩ hAsym hAcent
  have h2' : ∫ Z : Config N, (pairKernelAverage A Z) ^ 2 ∂(productLaw f s N) ≤
      kernelHSSq μ A := by
    rw [hpl]
    exact h2
  have hHS_le : kernelHSSq μ A ≤ Cker ^ 2 := by
    unfold kernelHSSq
    have hA_sq_int : ∀ z : Phase, Integrable (fun z' : Phase => (A z z') ^ 2) μ := by
      intro z
      have hsec : Measurable (fun z' : Phase => A z z') :=
        hAmeas.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)
      refine Integrable.of_bound (hsec.pow_const 2).aestronglyMeasurable (Cker ^ 2)
        (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hAb z z') 2
    have hinner : ∀ z : Phase, ∫ z' : Phase, (A z z') ^ 2 ∂μ ≤ Cker ^ 2 := by
      intro z
      calc ∫ z' : Phase, (A z z') ^ 2 ∂μ
          ≤ ∫ _z' : Phase, Cker ^ 2 ∂μ := by
            refine integral_mono (hA_sq_int z) (integrable_const _) fun z' => ?_
            have h1 := abs_le.mp (hAb z z')
            nlinarith [hCker0, h1.1, h1.2]
        _ = Cker ^ 2 := by
            rw [integral_const, Measure.real_def, measure_univ]
            simp
    have hinner_meas : AEStronglyMeasurable
        (fun z : Phase => ∫ z' : Phase, (A z z') ^ 2 ∂μ) μ := by
      have hsm : AEStronglyMeasurable
          (fun p : Phase × Phase => (A p.1 p.2) ^ 2) (μ.prod μ) :=
        (hAmeas.pow_const 2).aestronglyMeasurable
      exact hsm.integral_prod_right'
    have hinner_int : Integrable (fun z : Phase => ∫ z' : Phase, (A z z') ^ 2 ∂μ) μ := by
      refine Integrable.of_bound hinner_meas (Cker ^ 2)
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs]
      have hnn : 0 ≤ ∫ z' : Phase, (A z z') ^ 2 ∂μ :=
        integral_nonneg fun z' => sq_nonneg _
      rw [abs_of_nonneg hnn]
      exact hinner z
    calc ∫ z : Phase, (∫ z' : Phase, (A z z') ^ 2 ∂μ) ∂μ
        ≤ ∫ _z : Phase, Cker ^ 2 ∂μ := by
          refine integral_mono hinner_int (integrable_const _) fun z => hinner z
      _ = Cker ^ 2 := by
          rw [integral_const, Measure.real_def, measure_univ]
          simp
  haveI hprobG : IsProbabilityMeasure (productLaw f s N) := by
    rw [hpl]
    infer_instance
  have hpair_meas : Measurable (fun Z : Config N => pairKernelAverage A Z) :=
    measurable_pairKernelAverage hAmeas
  have hsqrt2_int : Integrable (fun Z : Config N => (pairKernelAverage A Z) ^ 2)
      (productLaw f s N) := by
    refine Integrable.of_bound (hpair_meas.pow_const 2).aestronglyMeasurable
      (((N : ℝ) * Cker) ^ 2) (Filter.Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    have hle : |pairKernelAverage A Z| ≤ (N : ℝ) * Cker := by
      exact pairKernelAverage_abs_le (N := N) hAb Z
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hpair_sq_le : ∫ Z : Config N, (pairKernelAverage A Z) ^ 2
      ∂(productLaw f s N) ≤ Cker ^ 2 := h2'.trans hHS_le
  have hlin := lintegral_abs_le_sqrt_sq (μ := productLaw f s N)
    (g := fun Z : Config N => pairKernelAverage A Z) hpair_meas.aemeasurable
  have hsqlin := smb_lintegral_ofReal_sq_eq_ofReal_integral_sq
    (μ := productLaw f s N) (g := fun Z : Config N => pairKernelAverage A Z) hsqrt2_int
  have hnn : 0 ≤ ∫ Z : Config N, (pairKernelAverage A Z) ^ 2
      ∂(productLaw f s N) := integral_nonneg fun Z => sq_nonneg _
  have hCker_eq : Cker = Cconst * exactTruncationScale N / softCutoffScale σ N := by
    dsimp [Cker, CP, CQ, Cconst]
    rw [tailBallR_eq _ ha]
    field_simp [hd.ne']
    ring
  rw [hAdef]
  calc (∫⁻ Z : Config N, ENNReal.ofReal |pairKernelAverage A Z|
        ∂(productLaw f s N))
      ≤ (∫⁻ Z : Config N, ENNReal.ofReal ((pairKernelAverage A Z) ^ 2)
          ∂(productLaw f s N)) ^ (1 / 2 : ℝ) := hlin
    _ = (ENNReal.ofReal (∫ Z : Config N, (pairKernelAverage A Z) ^ 2
          ∂(productLaw f s N))) ^ (1 / 2 : ℝ) := by rw [hsqlin]
    _ = ENNReal.ofReal ((∫ Z : Config N, (pairKernelAverage A Z) ^ 2
          ∂(productLaw f s N)) ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
    _ ≤ ENNReal.ofReal Cker := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.sqrt_eq_rpow]
        refine (Real.sqrt_le_sqrt hpair_sq_le).trans_eq ?_
        rw [Real.sqrt_sq hCker0]
    _ = ENNReal.ofReal (Cconst * exactTruncationScale N / softCutoffScale σ N) := by
        rw [hCker_eq]

end RieszChaos.ProofsB
