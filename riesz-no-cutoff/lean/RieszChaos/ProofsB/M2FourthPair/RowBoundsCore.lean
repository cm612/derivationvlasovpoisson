module

public import RieszChaos.ProofsB.M2FourthPair.TruncBounds
public import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.M2PairFourth

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc RieszChaos.ProofsB.SoftGrad

/-- Weighted column-`L¹` bound for the row `L²` norm of a kernel composition:
if `Q` has both row and column `L¹` bounds `C` and `P` has row `L²` bound
`CM`, then `P Q` has row `L²` bound `C * CM`. -/
lemma rowL2_kernelComposition_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP Csup C CM : ℝ} (hCP0 : 0 ≤ CP) (hCsup0 : 0 ≤ Csup)
    (hC0 : 0 ≤ C) (hCM0 : 0 ≤ CM)
    (hPb : ∀ z w, |P z w| ≤ CP) (hQsup : ∀ w z', |Q w z'| ≤ Csup)
    (hProw : ∀ z, rowL2 μ P z ≤ CM)
    (hQrow : ∀ w, ∫ z' : Phase, |Q w z'| ∂μ ≤ C)
    (hQcol : ∀ z', ∫ w : Phase, |Q w z'| ∂μ ≤ C) :
    ∀ z : Phase, rowL2 μ (kernelComposition μ P Q) z ≤ C * CM := by
  intro z
  have hrowL2sq : (rowL2 μ P z) ^ 2 = ∫ w : Phase, (P z w) ^ 2 ∂μ := rowL2_sq μ P z
  have hPz2_le : ∫ w : Phase, (P z w) ^ 2 ∂μ ≤ CM ^ 2 := by
    rw [← hrowL2sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hProw z) 2
  -- pointwise weighted Cauchy–Schwarz
  have hpoint : ∀ z' : Phase,
      (kernelComposition μ P Q z z') ^ 2 ≤
        (∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ) *
          (∫ w : Phase, |Q w z'| ∂μ) := by
    intro z'
    have hPsec : Measurable (fun w : Phase => P z w) :=
      hPm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)
    have hQsec : Measurable (fun w : Phase => Q w z') :=
      hQm.comp (measurable_id.prodMk ((measurable_const : Measurable fun _ : Phase => z')))
    have h := integral_mul_sq_le_weighted (ν := μ) (f := fun w : Phase => P z w)
      (g := fun w : Phase => Q w z') hPsec hQsec hCP0 hCsup0 (fun w => hPb z w)
      (fun w => hQsup w z')
    simpa [kernelComposition] using h
  -- integrability of the two slice-integral functions
  have hQabs_int : Integrable (fun p : Phase × Phase => |Q p.1 p.2|) (μ.prod μ) := by
    refine integrable_of_bounded_prob (C := Csup)
      (hQm.abs.comp measurable_id) (hCsup0) (fun p => ?_)
    simpa using hQsup p.1 p.2
  have hB_int : Integrable (fun z' : Phase => ∫ w : Phase, |Q w z'| ∂μ) μ := by
    simpa [Function.comp_def] using hQabs_int.integral_prod_right
  have hPz_sec : Measurable (fun w : Phase => (P z w) ^ 2) :=
    (hPm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)).pow_const 2
  let T : Phase × Phase → ℝ := fun p => (P z p.1) ^ 2 * |Q p.1 p.2|
  have hTm : Measurable T := by
    change Measurable (fun p : Phase × Phase => (P z p.1) ^ 2 * |Q p.1 p.2|)
    exact (hPz_sec.comp measurable_fst).mul (hQm.abs.comp measurable_id)
  have hTb : ∀ p : Phase × Phase, |T p| ≤ CP ^ 2 * Csup := by
    intro p
    dsimp only [T]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (abs_nonneg _)]
    have h1 : (P z p.1) ^ 2 ≤ CP ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hPb z p.1) 2
    exact mul_le_mul h1 (hQsup p.1 p.2) (abs_nonneg _) (sq_nonneg CP)
  have hT_int : Integrable T (μ.prod μ) :=
    integrable_of_bounded_prob (C := CP ^ 2 * Csup) hTm (by positivity) hTb
  have hA_int : Integrable (fun z' : Phase => ∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ) μ := by
    have h := hT_int.integral_prod_right
    simpa [T] using h
  have hAB_int : Integrable (fun z' : Phase =>
      (∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ) * (∫ w : Phase, |Q w z'| ∂μ)) μ := by
    refine hA_int.mul_bdd (c := C) hB_int.aestronglyMeasurable ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun w => abs_nonneg _)]
    exact hQcol z'
  have hFm : Measurable (Function.uncurry (kernelComposition μ P Q)) :=
    measurable_kernelComposition (μ := μ) hPm hQm
  have hFb : ∀ z z', |kernelComposition μ P Q z z'| ≤ CP * Csup :=
    fun z z' => abs_kernelComposition_le (μ := μ) hPm hQm hCP0 hCsup0 hPb hQsup z z'
  have hF2_int : Integrable (fun z' : Phase => (kernelComposition μ P Q z z') ^ 2) μ := by
    refine integrable_of_bounded_prob (C := (CP * Csup) ^ 2)
      (((hFm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)).pow_const 2))
      (by positivity) (fun z' => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hFb z z') 2
  have hmono := integral_mono hF2_int hAB_int hpoint
  -- compute the integral of `A`
  have hT_eq : ∫ z' : Phase, ∫ w : Phase, T (w, z') ∂μ ∂μ =
      ∫ w : Phase, (P z w) ^ 2 * (∫ z' : Phase, |Q w z'| ∂μ) ∂μ := by
    have hFub := integral_prod T hT_int
    have hAeq : (fun z' : Phase => ∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ) =
        fun z' => ∫ w : Phase, T (w, z') ∂μ := by
      funext z'; rfl
    have hinner : ∀ w : Phase,
        (∫ z' : Phase, T (w, z') ∂μ) = (P z w) ^ 2 * (∫ z' : Phase, |Q w z'| ∂μ) := by
      intro w
      dsimp only [T]
      exact integral_const_mul ((P z w) ^ 2) (fun z' : Phase => |Q w z'|)
    calc ∫ z' : Phase, ∫ w : Phase, T (w, z') ∂μ ∂μ
        = ∫ p : Phase × Phase, T p ∂(μ.prod μ) := (integral_prod_symm T hT_int).symm
      _ = ∫ w : Phase, ∫ z' : Phase, T (w, z') ∂μ ∂μ := hFub
      _ = ∫ w : Phase, (P z w) ^ 2 * (∫ z' : Phase, |Q w z'| ∂μ) ∂μ := by
          simp_rw [hinner]
  have hA_le : ∫ z' : Phase, ∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ ∂μ ≤
      C * CM ^ 2 := by
    rw [hT_eq]
    have hPz_int : Integrable (fun w : Phase => (P z w) ^ 2) μ := by
      refine integrable_of_bounded_prob (C := CP ^ 2) hPz_sec (sq_nonneg CP) (fun w => ?_)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hPb z w) 2
    have h1 : ∫ w : Phase, (P z w) ^ 2 * (∫ z' : Phase, |Q w z'| ∂μ) ∂μ ≤
        ∫ w : Phase, (P z w) ^ 2 * C ∂μ := by
      refine integral_mono (hPz_int.mul_bdd (c := C) ?_ ?_)
        (by simpa [mul_comm] using hPz_int.const_mul C) (fun w => ?_)
      · -- AEStronglyMeasurable of the row integral
        have hrow_int : Integrable (fun w : Phase => ∫ z' : Phase, |Q w z'| ∂μ) μ := by
          have hQabs_prod : Integrable (fun p : Phase × Phase => |Q p.1 p.2|) (μ.prod μ) := hQabs_int
          -- swap to put row variable first
          have hswap := hQabs_prod.swap.integral_prod_right
          -- hswap : Integrable (fun w => ∫ z', |Q w z'|?) check
          simpa [Function.comp_def] using hswap
        exact hrow_int.aestronglyMeasurable
      · filter_upwards with w
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z' => abs_nonneg _)]
        exact hQrow w
      · exact mul_le_mul_of_nonneg_left (hQrow w) (sq_nonneg _)
    have hconstlim : (fun w : Phase => (P z w) ^ 2 * C) = fun w => C * (P z w) ^ 2 := by
      funext w; ring
    calc ∫ w : Phase, (P z w) ^ 2 * (∫ z' : Phase, |Q w z'| ∂μ) ∂μ
        ≤ ∫ w : Phase, (P z w) ^ 2 * C ∂μ := h1
      _ = C * ∫ w : Phase, (P z w) ^ 2 ∂μ := by
          rw [show (fun w : Phase => (P z w) ^ 2 * C) = fun w => C * (P z w) ^ 2 by
            funext w; ring]
          rw [integral_const_mul]
      _ ≤ C * CM ^ 2 := mul_le_mul_of_nonneg_left hPz2_le hC0
  -- assemble
  have hF2_le : ∫ z' : Phase, (kernelComposition μ P Q z z') ^ 2 ∂μ ≤ C * C * CM ^ 2 := by
    calc ∫ z' : Phase, (kernelComposition μ P Q z z') ^ 2 ∂μ
        ≤ ∫ z' : Phase, (∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ) *
            (∫ w : Phase, |Q w z'| ∂μ) ∂μ := hmono
      _ ≤ ∫ z' : Phase, (∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ) * C ∂μ := by
          refine integral_mono hAB_int ?_ (fun z' => ?_)
          · refine hA_int.mul_bdd (c := C) aestronglyMeasurable_const ?_
            filter_upwards with z'
            rw [Real.norm_eq_abs, abs_of_nonneg hC0]
          · exact mul_le_mul_of_nonneg_left (hQcol z')
              (integral_nonneg fun w => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      _ = (∫ z' : Phase, ∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ ∂μ) * C := by
          rw [show (fun z' : Phase => (∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ) * C) =
            fun z' => C * (∫ w : Phase, (P z w) ^ 2 * |Q w z'| ∂μ) by
            funext z'; ring]
          rw [integral_const_mul]
          ring
      _ ≤ (C * CM ^ 2) * C := mul_le_mul_of_nonneg_right hA_le hC0
      _ = C * C * CM ^ 2 := by ring
  have hsq_bound : (rowL2 μ (kernelComposition μ P Q) z) ^ 2 ≤ (C * CM) ^ 2 := by
    rw [rowL2_sq μ (kernelComposition μ P Q) z]
    calc ∫ z' : Phase, (kernelComposition μ P Q z z') ^ 2 ∂μ
        ≤ C * C * CM ^ 2 := hF2_le
      _ = (C * CM) ^ 2 := by ring
  have hCM0' : 0 ≤ C * CM := mul_nonneg hC0 hCM0
  have hR0 : 0 ≤ rowL2 μ (kernelComposition μ P Q) z := by
    unfold rowL2
    exact Real.sqrt_nonneg _
  rw [sq_le_sq] at hsq_bound
  simpa [abs_of_nonneg hR0, abs_of_nonneg hCM0'] using hsq_bound


/-- Weighted column-`L¹` bound for the row `L²` norm of the transposed
composition `Q^* P`. -/
lemma rowL2_transposed_kernelComposition_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP Csup C CM : ℝ} (hCP0 : 0 ≤ CP) (hCsup0 : 0 ≤ Csup)
    (hC0 : 0 ≤ C) (hCM0 : 0 ≤ CM)
    (hPb : ∀ z w, |P z w| ≤ CP) (hQsup : ∀ w z', |Q w z'| ≤ Csup)
    (hProw : ∀ z, rowL2 μ P z ≤ CM)
    (hQcol : ∀ z', ∫ w : Phase, |Q w z'| ∂μ ≤ C) :
    ∀ z : Phase, rowL2 μ (kernelComposition μ (transposedKernel Q) P) z ≤ C * CM := by
  intro z
  have hP2prod_int : Integrable (fun p : Phase × Phase => (P p.1 p.2) ^ 2) (μ.prod μ) := by
    refine integrable_of_bounded_prob (C := CP ^ 2) (hPm.pow_const 2) (sq_nonneg CP) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hPb p.1 p.2) 2
  have hQzsec_abs : Measurable (fun w : Phase => |Q w z|) :=
    (hQm.comp (measurable_id.prodMk
      ((measurable_const : Measurable fun _ : Phase => z)))).abs
  have hQz_int : Integrable (fun w : Phase => |Q w z|) μ := by
    refine integrable_of_bounded_prob (C := Csup) hQzsec_abs hCsup0 (fun w => ?_)
    simpa using hQsup w z
  have hQz_int_enn : ∫ w : Phase, |Q w z| ∂μ ≤ C := hQcol z
  -- pointwise weighted Cauchy–Schwarz
  have hpoint : ∀ z' : Phase,
      (kernelComposition μ (transposedKernel Q) P z z') ^ 2 ≤
        (∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ) * (∫ w : Phase, |Q w z| ∂μ) := by
    intro z'
    have hPsec : Measurable (fun w : Phase => P w z') :=
      hPm.comp (measurable_id.prodMk ((measurable_const : Measurable fun _ : Phase => z')))
    have hQsec : Measurable (fun w : Phase => Q w z) :=
      hQm.comp (measurable_id.prodMk ((measurable_const : Measurable fun _ : Phase => z)))
    have h := integral_mul_sq_le_weighted (ν := μ) (f := fun w : Phase => P w z')
      (g := fun w : Phase => Q w z) hPsec hQsec hCP0 hCsup0 (fun w => hPb w z')
      (fun w => hQsup w z)
    have hcomm : kernelComposition μ (transposedKernel Q) P z z' =
        ∫ w : Phase, P w z' * Q w z ∂μ := by
      unfold kernelComposition transposedKernel
      apply integral_congr_ae; filter_upwards with w; ring
    rw [hcomm]
    exact h
  -- integrability of the slice-integral function
  let T2 : Phase × Phase → ℝ := fun p => (P p.1 p.2) ^ 2 * |Q p.1 z|
  have hT2m : Measurable T2 := by
    change Measurable (fun p : Phase × Phase => (P p.1 p.2) ^ 2 * |Q p.1 z|)
    exact (hPm.pow_const 2).mul (hQzsec_abs.comp measurable_fst)
  have hT2b : ∀ p : Phase × Phase, |T2 p| ≤ CP ^ 2 * Csup := by
    intro p
    dsimp only [T2]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (abs_nonneg _)]
    have h1 : (P p.1 p.2) ^ 2 ≤ CP ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hPb p.1 p.2) 2
    exact mul_le_mul h1 (hQsup p.1 z) (abs_nonneg _) (sq_nonneg CP)
  have hT2_int : Integrable T2 (μ.prod μ) :=
    integrable_of_bounded_prob (C := CP ^ 2 * Csup) hT2m (by positivity) hT2b
  have hA_int : Integrable (fun z' : Phase => ∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ) μ := by
    simpa [T2] using hT2_int.integral_prod_right
  -- integrability of `F2²`
  have hQtm : Measurable (Function.uncurry (transposedKernel Q)) := by
    have hfun : Function.uncurry (transposedKernel Q) =
        (Function.uncurry Q) ∘ Prod.swap := by funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  have hFm : Measurable (Function.uncurry (kernelComposition μ (transposedKernel Q) P)) :=
    measurable_kernelComposition (μ := μ) hQtm hPm
  have hFb : ∀ z z', |kernelComposition μ (transposedKernel Q) P z z'| ≤ CP * Csup := by
    intro z z'
    have h := abs_kernelComposition_le (μ := μ) hQtm hPm hCsup0 hCP0
      (fun a b => by simpa [transposedKernel] using hQsup b a) hPb z z'
    simpa [mul_comm] using h
  have hF2_int : Integrable (fun z' : Phase =>
      (kernelComposition μ (transposedKernel Q) P z z') ^ 2) μ := by
    refine integrable_of_bounded_prob (C := (CP * Csup) ^ 2)
      ((hFm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)).pow_const 2)
      (by positivity) (fun z' => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hFb z z') 2
  -- integrate the pointwise bound
  have hA_mul_int : Integrable (fun z' : Phase =>
      (∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ) * (∫ w : Phase, |Q w z| ∂μ)) μ := by
    simpa [mul_comm] using hA_int.mul_const (∫ w : Phase, |Q w z| ∂μ)
  have hmono := integral_mono hF2_int hA_mul_int hpoint
  -- evaluate the `A` integral by Fubini
  have hT2_eq : ∫ z' : Phase, ∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ ∂μ =
      ∫ w : Phase, (∫ z' : Phase, (P w z') ^ 2 ∂μ) * |Q w z| ∂μ := by
    have hFub := integral_prod T2 hT2_int
    have hsym := integral_prod_symm T2 hT2_int
    have hinner : ∀ w : Phase,
        (∫ z' : Phase, T2 (w, z') ∂μ) =
          (∫ z' : Phase, (P w z') ^ 2 ∂μ) * |Q w z| := by
      intro w
      dsimp only [T2]
      rw [show (fun z' : Phase => (P w z') ^ 2 * |Q w z|) =
          fun z' => |Q w z| * (P w z') ^ 2 by funext z'; ring]
      rw [integral_const_mul]
      ring
    calc ∫ z' : Phase, ∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ ∂μ
        = ∫ p : Phase × Phase, T2 p ∂(μ.prod μ) := by
          rw [hsym]
      _ = ∫ w : Phase, ∫ z' : Phase, T2 (w, z') ∂μ ∂μ := hFub
      _ = ∫ w : Phase, (∫ z' : Phase, (P w z') ^ 2 ∂μ) * |Q w z| ∂μ := by
          simp_rw [hinner]
  have hrowP_eq : ∀ w : Phase, (∫ z' : Phase, (P w z') ^ 2 ∂μ) = (rowL2 μ P w) ^ 2 := by
    intro w; exact (rowL2_sq μ P w).symm
  have hrowP_int : Integrable (fun w : Phase => ∫ z' : Phase, (P w z') ^ 2 ∂μ) μ := by
    simpa using hP2prod_int.integral_prod_left
  have hrowP_mul_int : Integrable (fun w : Phase =>
      (∫ z' : Phase, (P w z') ^ 2 ∂μ) * |Q w z|) μ := by
    refine hrowP_int.mul_bdd (c := Csup) hQzsec_abs.aestronglyMeasurable ?_
    filter_upwards with w
    exact (by simpa using hQsup w z)
  have hA_le : ∫ w : Phase, (∫ z' : Phase, (P w z') ^ 2 ∂μ) * |Q w z| ∂μ ≤
      CM ^ 2 * C := by
    have hbnd : ∀ w : Phase,
        (∫ z' : Phase, (P w z') ^ 2 ∂μ) * |Q w z| ≤ CM ^ 2 * |Q w z| := by
      intro w
      rw [hrowP_eq w]
      have h1 : (rowL2 μ P w) ^ 2 ≤ CM ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hProw w) 2
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    calc ∫ w : Phase, (∫ z' : Phase, (P w z') ^ 2 ∂μ) * |Q w z| ∂μ
        ≤ ∫ w : Phase, CM ^ 2 * |Q w z| ∂μ :=
          integral_mono hrowP_mul_int (hQz_int.const_mul (CM ^ 2)) hbnd
      _ = CM ^ 2 * ∫ w : Phase, |Q w z| ∂μ := by
          rw [show (fun w : Phase => CM ^ 2 * |Q w z|) =
              fun w => CM ^ 2 * |Q w z| from rfl]
          exact integral_const_mul _ _
      _ ≤ CM ^ 2 * C := mul_le_mul_of_nonneg_left hQz_int_enn (sq_nonneg CM)
  have hF2_le : ∫ z' : Phase,
      (kernelComposition μ (transposedKernel Q) P z z') ^ 2 ∂μ ≤ C * C * CM ^ 2 := by
    have hBnonneg : 0 ≤ ∫ w : Phase, |Q w z| ∂μ := integral_nonneg fun w => abs_nonneg _
    calc ∫ z' : Phase, (kernelComposition μ (transposedKernel Q) P z z') ^ 2 ∂μ
        ≤ ∫ z' : Phase, (∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ) *
            (∫ w : Phase, |Q w z| ∂μ) ∂μ := hmono
      _ = (∫ z' : Phase, ∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ ∂μ) *
            (∫ w : Phase, |Q w z| ∂μ) := by
          rw [show (fun z' : Phase => (∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ) *
              (∫ w : Phase, |Q w z| ∂μ)) =
              fun z' => (∫ w : Phase, |Q w z| ∂μ) *
                (∫ w : Phase, (P w z') ^ 2 * |Q w z| ∂μ) by funext z'; ring]
          rw [integral_const_mul]
          ring
      _ = (∫ w : Phase, (∫ z' : Phase, (P w z') ^ 2 ∂μ) * |Q w z| ∂μ) *
            (∫ w : Phase, |Q w z| ∂μ) := by rw [hT2_eq]
      _ ≤ (CM ^ 2 * C) * C := by
          exact mul_le_mul hA_le hQz_int_enn hBnonneg (by positivity)
      _ = C * C * CM ^ 2 := by ring
  have hsq_bound : (rowL2 μ (kernelComposition μ (transposedKernel Q) P) z) ^ 2 ≤
      (C * CM) ^ 2 := by
    rw [rowL2_sq μ (kernelComposition μ (transposedKernel Q) P) z]
    calc ∫ z' : Phase, (kernelComposition μ (transposedKernel Q) P z z') ^ 2 ∂μ
        ≤ C * C * CM ^ 2 := hF2_le
      _ = (C * CM) ^ 2 := by ring
  have hR0 : 0 ≤ rowL2 μ (kernelComposition μ (transposedKernel Q) P) z := by
    unfold rowL2; exact Real.sqrt_nonneg _
  have hCM0' : 0 ≤ C * CM := mul_nonneg hC0 hCM0
  rw [sq_le_sq] at hsq_bound
  simpa [abs_of_nonneg hR0, abs_of_nonneg hCM0'] using hsq_bound


end RieszChaos.ProofsB.M2PairFourth
