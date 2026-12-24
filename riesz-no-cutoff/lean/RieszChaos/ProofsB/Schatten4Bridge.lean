module

public import RieszChaos.Setting.C2Linearised
public import RieszChaos.Setting.C2Profile
public import RieszChaos.ProofsB.KernelNorm
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.ProofsB.RowIntegrability
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Operator-theoretic `S_4` bridge for integral kernels

For a measurable kernel `K` on a finite measure space `(X, μ)` with Schur
bounds, and a Hilbert--Schmidt majorant `A` for the absolute-value composition
kernel
`∫ w, |K w z * K w z'| dμ(w) ≤ A(z,z')`,
the operator `T` represented by `K` is in `S_4`, and
`‖T‖_{S_4}² = ‖T† T‖_{HS} ≤ ‖A‖_{L²(μ×μ)}`.

This is the operator-theoretic bridge from the analytic composition-kernel
bound of `lem:schatten` (TeX 475--482) to `IsSchatten4` and `schatten4Norm`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

/-! ## Definition of the composition kernel and its majorant -/

/-- The composition kernel `z, z' ↦ ∫ w, K w z * K w z' dμ(w)` of `T^* T`. -/
noncomputable def schatten4CompKernel {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℝ) (z z' : X) : ℝ :=
  ∫ w, K w z * K w z' ∂μ

/-- Generic Schur data for a kernel: measurability and finite `L¹` row and
column bounds. -/
def Schatten4SchurData {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) : Prop :=
  Measurable (Function.uncurry K) ∧
  (∃ C : ℝ≥0, ∀ᵐ z ∂μ, ∫⁻ z' : X, ‖K z z'‖ₑ ∂μ ≤ (C : ℝ≥0∞)) ∧
  (∃ C : ℝ≥0, ∀ᵐ z' ∂μ, ∫⁻ z : X, ‖K z z'‖ₑ ∂μ ≤ (C : ℝ≥0∞))

/-- The analytic input of `lem:schatten`: a square-integrable majorant `A` for
the absolute composition kernel.  The lintegral form is immune to the
Bochner-integral junk value at nonintegrable points. -/
def Schatten4CompBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) (A : X → X → ℝ) : Prop :=
  IsHilbertSchmidtKernel μ A ∧
  (∀ᵐ p ∂(μ.prod μ), 0 ≤ A p.1 p.2) ∧
  ∀ᵐ p ∂(μ.prod μ),
    ∫⁻ w, ‖K w p.1 * K w p.2‖ₑ ∂μ ≤ ENNReal.ofReal (A p.1 p.2)

/-- Fixing the second variable of a measurable kernel preserves measurability. -/
lemma measurable_fix_snd {X : Type*} [MeasurableSpace X] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (z : X) :
    Measurable (fun w : X => K w z) := by
  have hsel : Measurable (fun w : X => (w, z)) := by fun_prop
  have h := hKm.comp hsel
  simpa only [Function.comp_def, Function.uncurry] using h

/-! ## Elementary consequences of the lintegral majorant -/

/-- A measurable function with finite `lintegral` of its `eNorm` is Bochner
integrable, with the corresponding real norm-integral bound. -/
lemma integrable_and_integral_norm_le_of_lintegral_bound {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {g : X → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hg : Measurable g)
    (h : ∫⁻ w, ‖g w‖ₑ ∂μ ≤ ENNReal.ofReal a) :
    Integrable g μ ∧ ∫ w, ‖g w‖ ∂μ ≤ a := by
  have hfin : ∫⁻ w, ‖g w‖ₑ ∂μ < ⊤ := lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hint : Integrable g μ := ⟨hg.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable]
  calc (∫⁻ w, ‖g w‖ₑ ∂μ).toReal ≤ (ENNReal.ofReal a).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = a := ENNReal.toReal_ofReal ha

/-- Under a composition majorant, the product `K · z * K · z'` is integrable
and its absolute integral is at most `a`. -/
lemma schatten4_comp_pointwise_of_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {z z' : X} {a : ℝ}
    (ha : 0 ≤ a)
    (hcomp : ∫⁻ w, ‖K w z * K w z'‖ₑ ∂μ ≤ ENNReal.ofReal a) :
    Integrable (fun w => K w z * K w z') μ ∧
      ∫ w, ‖K w z * K w z'‖ ∂μ ≤ a := by
  have hmeas : Measurable (fun w => K w z * K w z') := by
    exact (measurable_fix_snd hKm z).mul (measurable_fix_snd hKm z')
  exact integrable_and_integral_norm_le_of_lintegral_bound ha hmeas hcomp

/-! ## Hilbert--Schmidt property of the composition kernel -/

/-- The uncurried composition kernel is strongly measurable when `K` has
measurable uncurried form. -/
lemma schatten4CompKernel_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) :
    StronglyMeasurable (Function.uncurry (schatten4CompKernel μ K)) := by
  let F : (X × X) × X → ℝ := fun q => K q.2 q.1.1 * K q.2 q.1.2
  have h1 : Measurable (fun q : (X × X) × X => K q.2 q.1.1) := by
    have hsel : Measurable (fun q : (X × X) × X => (q.2, q.1.1)) := by fun_prop
    have h := hKm.comp hsel
    simpa only [Function.comp_def, Function.uncurry] using h
  have h2 : Measurable (fun q : (X × X) × X => K q.2 q.1.2) := by
    have hsel : Measurable (fun q : (X × X) × X => (q.2, q.1.2)) := by fun_prop
    have h := hKm.comp hsel
    simpa only [Function.comp_def, Function.uncurry] using h
  have hF : StronglyMeasurable F := (h1.mul h2).stronglyMeasurable
  have hint : StronglyMeasurable
      (fun p : X × X => ∫ w : X, F (p, w) ∂μ) :=
    hF.integral_prod_right' (ν := μ)
  have hfun : (fun p : X × X => ∫ w : X, F (p, w) ∂μ) =
      Function.uncurry (schatten4CompKernel μ K) := by
    funext p
    rfl
  rwa [hfun] at hint

/-- Pointwise majorant for the composition kernel. -/
lemma schatten4CompKernel_abs_le_majorant {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K A : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hAB : Schatten4CompBound μ K A) :
    ∀ᵐ p ∂(μ.prod μ),
      ‖schatten4CompKernel μ K p.1 p.2‖ ≤ A p.1 p.2 := by
  obtain ⟨hA_hs, hA_nonneg, hcomp⟩ := hAB
  filter_upwards [hA_nonneg, hcomp] with p hp0 hpcomp
  have hp := schatten4_comp_pointwise_of_bound hKm hp0 hpcomp
  have hC_abs : |schatten4CompKernel μ K p.1 p.2| ≤
      ∫ w, ‖K w p.1 * K w p.2‖ ∂μ := by
    have hnorm := norm_integral_le_integral_norm (μ := μ)
      (fun w : X => K w p.1 * K w p.2)
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm
  have hle : |schatten4CompKernel μ K p.1 p.2| ≤ A p.1 p.2 :=
    hC_abs.trans hp.2
  simpa [Real.norm_eq_abs] using hle

/-- Under a square-integrable composition majorant `A`, the composition kernel
itself is a Hilbert--Schmidt kernel. -/
lemma schatten4CompKernel_isHilbertSchmidt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K A : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hAB : Schatten4CompBound μ K A) :
    IsHilbertSchmidtKernel μ (schatten4CompKernel μ K) := by
  obtain ⟨hA_hs, hA_nonneg, hcomp⟩ := hAB
  have hC_meas : AEStronglyMeasurable (Function.uncurry (schatten4CompKernel μ K))
      (μ.prod μ) :=
    (schatten4CompKernel_stronglyMeasurable (μ := μ) hKm).aestronglyMeasurable
      (μ := μ.prod μ)
  have hbound : ∀ᵐ p ∂(μ.prod μ),
      ‖Function.uncurry (schatten4CompKernel μ K) p‖ ≤ A p.1 p.2 := by
    simpa [Function.uncurry] using
      schatten4CompKernel_abs_le_majorant (μ := μ) hKm ⟨hA_hs, hA_nonneg, hcomp⟩
  exact hA_hs.mono' hC_meas hbound

/-- The composition kernel has kernel Hilbert--Schmidt norm at most that of its
majorant `A`. -/
lemma schatten4CompKernel_kernelHSNorm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K A : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hAB : Schatten4CompBound μ K A) :
    kernelHSNorm μ (schatten4CompKernel μ K) ≤ kernelHSNorm μ A := by
  obtain ⟨hA_hs, hA_nonneg, hcomp⟩ := hAB
  have hC_hs : IsHilbertSchmidtKernel μ (schatten4CompKernel μ K) :=
    schatten4CompKernel_isHilbertSchmidt hKm ⟨hA_hs, hA_nonneg, hcomp⟩
  have hC_le := schatten4CompKernel_abs_le_majorant (μ := μ) hKm ⟨hA_hs, hA_nonneg, hcomp⟩
  have hsq : kernelHSNormSq μ (schatten4CompKernel μ K) ≤ kernelHSNormSq μ A := by
    unfold kernelHSNormSq
    refine integral_mono_ae ?_ ?_ ?_
    · simpa [Function.uncurry] using hC_hs.integrable_sq
    · simpa [Function.uncurry] using hA_hs.integrable_sq
    · filter_upwards [hC_le] with p hp
      rw [← sq_abs (schatten4CompKernel μ K p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [kernelHSNorm, kernelHSNorm]
  exact Real.sqrt_le_sqrt hsq

/-! ## Fixed-`z` integrability for Fubini -/

/-- For a fixed `z` and `f ∈ L²(μ)`, the double integrand
`(w,y) ↦ K w z * (K w y * f y)` is integrable on `μ × μ` for `μ`-a.e. `z`. -/
lemma schatten4Comp_integrable_fixed_z {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K A : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (hAB : Schatten4CompBound μ K A)
    (f : Lp ℝ 2 μ) :
    ∀ᵐ z ∂μ, Integrable
      (Function.uncurry (fun (w y : X) => K w z * (K w y * (f : X → ℝ) y)))
      (μ.prod μ) := by
  obtain ⟨hA_hs, hA_nonneg, hcomp⟩ := hAB
  have hAsec : ∀ᵐ z ∂μ, MemLp (fun y : X => A z y) 2 μ :=
    op_ae_memLp_section hA_hs
  have hf_abs : MemLp (fun y : X => |(f : X → ℝ) y|) 2 μ := by
    simpa [Real.norm_eq_abs] using (Lp.memLp f).norm
  have hholder : ENNReal.HolderTriple (2 : ENNReal) 2 1 := by
    have h := ENNReal.HolderTriple.of (2 : ENNReal) 2
    rwa [ENNReal.inv_two_add_inv_two, inv_one] at h
  have hAz_abs : ∀ᵐ z ∂μ, Integrable (fun y : X => A z y * |(f : X → ℝ) y|) μ := by
    filter_upwards [hAsec] with z hz
    exact MemLp.integrable_mul hz hf_abs
  filter_upwards [hAz_abs, Measure.ae_ae_of_ae_prod hA_nonneg,
    Measure.ae_ae_of_ae_prod hcomp] with z hAzint hAn hCn
  let G : X → X → ℝ := fun w y => K w z * (K w y * (f : X → ℝ) y)
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
    have h1 : Measurable (fun p : X × X => K p.1 z) := by
      have hsel : Measurable (fun p : X × X => (p.1, z)) := by fun_prop
      have h := hKm.comp hsel
      simpa only [Function.comp_def, Function.uncurry] using h
    have h2 : AEStronglyMeasurable (fun p : X × X => K p.1 p.2) (μ.prod μ) :=
      hKm.aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : X × X => (f : X → ℝ) p.2) (μ.prod μ) :=
      (Lp.aestronglyMeasurable f).comp_snd
    have hEq : ((fun p : X × X => K p.1 z) *
        ((fun p : X × X => K p.1 p.2) * (fun p : X × X => (f : X → ℝ) p.2))) =
        Function.uncurry G := by
      funext p
      rfl
    rw [← hEq]
    exact (h1.aestronglyMeasurable).mul (h2.mul h3)
  have hslice : ∀ᵐ y ∂μ, Integrable (fun w : X => G w y) μ := by
    filter_upwards [hAn, hCn] with y hA0 hCbound
    have hmeaswy : Measurable (fun w : X => K w z * K w y) :=
      (measurable_fix_snd hKm z).mul (measurable_fix_snd hKm y)
    have hp := integrable_and_integral_norm_le_of_lintegral_bound hA0 hmeaswy hCbound
    refine (hp.1.mul_const ((f : X → ℝ) y)).congr
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [G]
    ring
  have houter : Integrable (fun y : X => ∫ w : X, ‖G w y‖ ∂μ) μ := by
    have houter_meas : AEStronglyMeasurable
        (fun y : X => ∫ w : X, ‖G w y‖ ∂μ) μ := by
      have hswap : AEStronglyMeasurable
          (fun p : X × X => ‖G p.2 p.1‖) (μ.prod μ) := by
        have hcomp := hG_meas.norm.comp_measurePreserving
          (Measure.measurePreserving_swap (μ := μ) (ν := μ))
        simpa [Function.comp_def, G, Function.uncurry] using hcomp
      exact hswap.integral_prod_right' (ν := μ)
    refine Integrable.mono' hAzint houter_meas ?_
    filter_upwards [hAn, hCn] with y hA0 hCbound
    have hmeaswy : Measurable (fun w : X => K w z * K w y) :=
      (measurable_fix_snd hKm z).mul (measurable_fix_snd hKm y)
    have hp := integrable_and_integral_norm_le_of_lintegral_bound hA0 hmeaswy hCbound
    have hnorm_eq : (fun w : X => ‖G w y‖) =
        fun w : X => ‖K w z * K w y‖ * |(f : X → ℝ) y| := by
      funext w
      simp only [G, Real.norm_eq_abs, abs_mul]
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun w => norm_nonneg (G w y))]
    rw [hnorm_eq, integral_mul_const]
    exact mul_le_mul_of_nonneg_right hp.2 (abs_nonneg _)
  exact (integrable_prod_iff' hG_meas).mpr ⟨hslice, houter⟩

/-! ## Representation of `T† T` by the composition kernel -/

/-- If `T` is represented by a Schur kernel `K` and the composition kernel
has a square-integrable majorant `A`, then `T† ∘ T` is represented by the
composition kernel. -/
lemma schatten4CompKernel_represents {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K A : X → X → ℝ}
    (hK : Schatten4SchurData μ K) (hAB : Schatten4CompBound μ K A)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (schatten4CompKernel μ K)
      (ContinuousLinearMap.adjoint T ∘L T) := by
  intro f
  change ∀ᵐ z ∂μ, ((ContinuousLinearMap.adjoint T (T f) : Lp ℝ 2 μ) : X → ℝ) z =
    ∫ y, schatten4CompKernel μ K z y * (f : X → ℝ) y ∂μ
  obtain ⟨hKm, hrow, hcol⟩ := hK
  obtain ⟨Cr, hrow⟩ := hrow
  obtain ⟨Cc, hcol⟩ := hcol
  have hadj : RepresentsIntegralOperator (fun z z' : X => K z' z)
      (ContinuousLinearMap.adjoint T) :=
    op_adjoint_of_integrable
      (fun f => op_schur_hL2 hKm Cr hrow Cc hcol f)
      (fun f g => op_integrable_schur_mul hKm ⟨Cr, hrow⟩ ⟨Cc, hcol⟩ f g) hT
  have hTadj_f : ∀ᵐ z ∂μ,
      ((ContinuousLinearMap.adjoint T (T f) : Lp ℝ 2 μ) : X → ℝ) z =
      ∫ w, K w z * ((T f : Lp ℝ 2 μ) : X → ℝ) w ∂μ := by
    simpa using hadj (T f)
  have hTf : ∀ᵐ w ∂μ, ((T f : Lp ℝ 2 μ) : X → ℝ) w =
      ∫ y, K w y * (f : X → ℝ) y ∂μ := hT f
  have hFint := schatten4Comp_integrable_fixed_z hKm hAB f
  filter_upwards [hTadj_f, hFint] with z hz hzf
  rw [hz]
  have hFub := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun (w y : X) => K w z * (K w y * (f : X → ℝ) y)) hzf
  calc
    ∫ w, K w z * ((T f : Lp ℝ 2 μ) : X → ℝ) w ∂μ
        = ∫ w, K w z * (∫ y, K w y * (f : X → ℝ) y ∂μ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hTf] with w hw
          rw [hw]
    _ = ∫ w, ∫ y, K w z * (K w y * (f : X → ℝ) y) ∂μ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards with w
          rw [← integral_const_mul]
    _ = ∫ y, ∫ w, K w z * (K w y * (f : X → ℝ) y) ∂μ ∂μ := hFub
    _ = ∫ y, (∫ w, K w z * K w y ∂μ) * (f : X → ℝ) y ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards with y
          rw [← integral_mul_const]
          congr 1
          funext w
          ring
    _ = ∫ y, schatten4CompKernel μ K z y * (f : X → ℝ) y ∂μ := rfl

/-! ## Main operator-theoretic bridge -/

/-- **Operator-theoretic `S_4` bridge.**  If `T` is represented by a Schur
kernel `K`, and `A` is an `L²(μ × μ)` majorant of the absolute composition
kernel, then `T ∈ S_4` and the `S_4` norm satisfies
`‖T‖_{S_4}² ≤ ‖A‖_{L²(μ × μ)}`. -/
theorem isSchatten4_of_compBound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K A : X → X → ℝ}
    (hK : Schatten4SchurData μ K) (hAB : Schatten4CompBound μ K A)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    IsSchatten4 T ∧
      ∀ h : IsSchatten4 T,
        schatten4Norm T h ^ 2 ≤ kernelHSNorm μ A := by
  have hKm := hK.1
  have hC_hs : IsHilbertSchmidtKernel μ (schatten4CompKernel μ K) :=
    schatten4CompKernel_isHilbertSchmidt hKm hAB
  have hC_rep : RepresentsIntegralOperator (schatten4CompKernel μ K)
      (ContinuousLinearMap.adjoint T ∘L T) :=
    schatten4CompKernel_represents hK hAB hT
  have hHS : IsHilbertSchmidt (ContinuousLinearMap.adjoint T ∘L T) :=
    isHilbertSchmidt_of_representsIntegralOperator_proof hC_hs hC_rep
  have hT4 : IsSchatten4 T := hHS
  refine ⟨hT4, fun h => ?_⟩
  have hproof : h = hT4 := Subsingleton.elim h hT4
  rw [hproof]
  have hsch : schatten4Norm T hT4 ^ 2 =
      hsNorm (ContinuousLinearMap.adjoint T ∘L T) hHS := by
    unfold schatten4Norm
    exact Real.sq_sqrt (hsNorm_nonneg _ _)
  rw [hsch]
  exact (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hC_hs hC_rep hHS).trans
    (schatten4CompKernel_kernelHSNorm_le hKm hAB)

/-! ## Specialisation to the pulled-back linearised generator -/

/-- From a uniform composition-kernel majorant bound for the pulled-back
generator kernels, obtain the uniform `S_4` bound `hT4` required by
`lem:schatten`. -/
theorem hT4_of_pulledBack_compBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) (D : LinearisedPropagatorData α T f)
    (A : ℝ → Phase → Phase → ℝ) {K : ℝ}
    (hcomp : ∀ s (hs : s ∈ profileTimeInterval T),
      Schatten4CompBound (vlasovMeasure f 0)
        (pulledBackKernel α f D.Φ s) (A s))
    (hA : ∀ s (hs : s ∈ profileTimeInterval T),
      kernelHSNorm (vlasovMeasure f 0) (A s) ≤ K) :
    ∃ hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s),
      ∀ s (hs : s ∈ profileTimeInterval T),
        schatten4Norm (D.Tfam s) (hT4 s hs) ≤ Real.sqrt K := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  have hbound : ∀ s (hs : s ∈ profileTimeInterval T),
      ∃ h : IsSchatten4 (D.Tfam s),
        schatten4Norm (D.Tfam s) h ≤ Real.sqrt K := by
    intro s hs
    have hS := D.kernel_schur s hs
    let hSdata : Schatten4SchurData (vlasovMeasure f 0)
        (pulledBackKernel α f D.Φ s) :=
      ⟨hS.measurable, hS.row, hS.column⟩
    have hmain := isSchatten4_of_compBound (μ := vlasovMeasure f 0)
      hSdata (hcomp s hs) (D.propagator.represents s hs)
    refine ⟨hmain.1, ?_⟩
    have hsq : schatten4Norm (D.Tfam s) hmain.1 ^ 2 ≤ K :=
      (hmain.2 hmain.1).trans (hA s hs)
    have hx0 : 0 ≤ schatten4Norm (D.Tfam s) hmain.1 :=
      schatten4Norm_nonneg _ _
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hx0] at hsqrt
  classical
  let hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s) :=
    fun s hs => Classical.choose (hbound s hs)
  refine ⟨hT4, ?_⟩
  intro s hs
  exact Classical.choose_spec (hbound s hs)

/-! ## A concrete endpoint-compatible majorant interface -/

/-- The physical endpoint majorant `C (1 + |x - x'|^{-1})` of the
composition kernel, in phase-space variables. -/
noncomputable def schatten4PhysMajorant (C : ℝ) (z z' : Phase) : ℝ :=
  C * (1 + ‖position z - position z'‖ ^ (-(1 : ℝ)))

/-- The endpoint majorant pulled back to the fixed initial Vlasov frame. -/
noncomputable def schatten4EndpointMajorant (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (C : ℝ) (z z' : Phase) : ℝ :=
  schatten4PhysMajorant C (Φ s 0 z) (Φ s 0 z')

/-- The physical endpoint majorant is nonnegative when `C ≥ 0`. -/
lemma schatten4PhysMajorant_nonneg {C : ℝ} (hC : 0 ≤ C) (z z' : Phase) :
    0 ≤ schatten4PhysMajorant C z z' := by
  unfold schatten4PhysMajorant
  have hpow : 0 ≤ ‖position z - position z'‖ ^ (-(1 : ℝ)) :=
    Real.rpow_nonneg (norm_nonneg _) _
  positivity

/-- The pulled-back endpoint majorant is nonnegative when `C ≥ 0`. -/
lemma schatten4EndpointMajorant_nonneg {Φ : ℝ → ℝ → Phase → Phase} {s C : ℝ}
    (hC : 0 ≤ C) (z z' : Phase) :
    0 ≤ schatten4EndpointMajorant Φ s C z z' :=
  schatten4PhysMajorant_nonneg hC _ _


/-! ## Transporting a physical composition majorant to the fixed frame -/

/-- If the physical generator kernel has a square-integrable composition
majorant `C(1+|x-x'|^{-1})` against `vlasovMeasure f s`, then the pulled-back
kernel has the corresponding `Schatten4CompBound` against the fixed initial
measure. -/
theorem schatten4CompBound_of_phys {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {C : ℝ} (hC : 0 ≤ C)
    (hphys_hs : IsHilbertSchmidtKernel (vlasovMeasure f s) (schatten4PhysMajorant C))
    (hphys_comp : ∀ᵐ p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)),
      ∫⁻ w, ‖linearisedKernel α f s w p.1 * linearisedKernel α f s w p.2‖ₑ
          ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal (schatten4PhysMajorant C p.1 p.2)) :
    Schatten4CompBound (vlasovMeasure f 0) (pulledBackKernel α f D.Φ s)
      (schatten4EndpointMajorant D.Φ s C) := by
  have hmp : MeasurePreserving (D.Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s) :=
    D.frame.pushes_measure s hs
  have emb : MeasurableEmbedding (D.Φ s 0) :=
    pl_forwardCharacteristic_measurableEmbedding D.frame hs
  have hmp2 : MeasurePreserving (Prod.map (D.Φ s 0) (D.Φ s 0))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    hmp.prod hmp
  have hA_hs : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (schatten4EndpointMajorant D.Φ s C) := by
    have hcomp := hphys_hs.comp_measurePreserving hmp2
    have hfun : Function.uncurry (schatten4EndpointMajorant D.Φ s C) =
        Function.uncurry (schatten4PhysMajorant C) ∘
          Prod.map (D.Φ s 0) (D.Φ s 0) := by
      funext p
      rfl
    simpa only [IsHilbertSchmidtKernel, hfun] using hcomp
  refine ⟨hA_hs, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun p =>
      schatten4EndpointMajorant_nonneg hC p.1 p.2
  · -- transport the physical a.e. bound through `Φ s 0 × Φ s 0`
    have hpull : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
        ∫⁻ w, ‖linearisedKernel α f s w (D.Φ s 0 p.1) *
            linearisedKernel α f s w (D.Φ s 0 p.2)‖ₑ ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (schatten4PhysMajorant C (D.Φ s 0 p.1) (D.Φ s 0 p.2)) :=
      hmp2.quasiMeasurePreserving.ae hphys_comp
    filter_upwards [hpull] with p hp
    have hlin : ∫⁻ w, ‖pulledBackKernel α f D.Φ s w p.1 *
          pulledBackKernel α f D.Φ s w p.2‖ₑ ∂(vlasovMeasure f 0) =
        ∫⁻ w, ‖linearisedKernel α f s w (D.Φ s 0 p.1) *
            linearisedKernel α f s w (D.Φ s 0 p.2)‖ₑ ∂(vlasovMeasure f s) := by
      have hEq : (fun w : Phase => ‖pulledBackKernel α f D.Φ s w p.1 *
            pulledBackKernel α f D.Φ s w p.2‖ₑ) =
          (fun w : Phase => ‖linearisedKernel α f s w (D.Φ s 0 p.1) *
            linearisedKernel α f s w (D.Φ s 0 p.2)‖ₑ) ∘ (D.Φ s 0) := by
        funext w
        rfl
      rw [hEq]
      exact hmp.lintegral_comp_emb emb
        (fun w : Phase => ‖linearisedKernel α f s w (D.Φ s 0 p.1) *
          linearisedKernel α f s w (D.Φ s 0 p.2)‖ₑ)
    rw [hlin]
    simpa [schatten4EndpointMajorant, schatten4PhysMajorant] using hp

/-- **Uniform `hT4` from a physical composition majorant.**  If for every
`s ∈ profileTimeInterval T` the physical generator kernel has the
`C(1+|x-x'|^{-1})` square-integrable composition majorant against
`vlasovMeasure f s`, and the pulled-back majorant has a uniform
Hilbert--Schmidt kernel norm bound, then `hT4` holds with a uniform `S₄`
norm bound. -/
theorem hT4_of_physCompBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) (D : LinearisedPropagatorData α T f)
    {C K : ℝ} (hC : 0 ≤ C)
    (hphys_hs : ∀ s (hs : s ∈ profileTimeInterval T),
      IsHilbertSchmidtKernel (vlasovMeasure f s) (schatten4PhysMajorant C))
    (hphys_comp : ∀ s (hs : s ∈ profileTimeInterval T),
      ∀ᵐ p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)),
        ∫⁻ w, ‖linearisedKernel α f s w p.1 * linearisedKernel α f s w p.2‖ₑ
            ∂(vlasovMeasure f s) ≤
          ENNReal.ofReal (schatten4PhysMajorant C p.1 p.2))
    (hA : ∀ s (hs : s ∈ profileTimeInterval T),
      kernelHSNorm (vlasovMeasure f 0) (schatten4EndpointMajorant D.Φ s C) ≤ K) :
    ∃ hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s),
      ∀ s (hs : s ∈ profileTimeInterval T),
        schatten4Norm (D.Tfam s) (hT4 s hs) ≤ Real.sqrt K := by
  refine hT4_of_pulledBack_compBound hbase D (fun s => schatten4EndpointMajorant D.Φ s C)
    (K := K) ?_ ?_
  · intro s hs
    exact schatten4CompBound_of_phys D hs hC (hphys_hs s hs) (hphys_comp s hs)
  · intro s hs
    exact hA s hs


end RieszChaos.ProofsB
