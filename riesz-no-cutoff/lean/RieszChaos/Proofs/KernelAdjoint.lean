module

public import RieszChaos.Proofs.KernelHS
public import RieszChaos.Setting.Linearised

/-!
# Adjoint kernel representation (task 3)

General reduction `op_adjoint_of_integrable`: if the integrands `K(x,y) f(y) g(x)`
are integrable for all `f, g ∈ L²(μ)` and the transposed-section integrals
`∫ K(y,z) f(y) dμ(y)` lie in `L²(μ)`, then `T†` is represented by the transposed
kernel. The Hilbert–Schmidt case supplies both hypotheses.
-/

@[expose] public section

namespace RieszChaos.Proofs

open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace

variable {X : Type*} [MeasurableSpace X]

/-- General adjoint reduction. -/
theorem op_adjoint_of_integrable {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hL2 : ∀ f : Lp ℝ 2 μ, MemLp (fun z => ∫ y, K y z * (f : X → ℝ) y ∂μ) 2 μ)
    (hint : ∀ f g : Lp ℝ 2 μ,
      Integrable (fun p : X × X => K p.1 p.2 * f p.2 * g p.1) (μ.prod μ))
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (fun z z' => K z' z) (ContinuousLinearMap.adjoint T) := by
  intro f
  obtain ⟨hfL, hfcoe⟩ : ∃ v : Lp ℝ 2 μ,
      (v : X → ℝ) =ᵐ[μ] fun z => ∫ y, K y z * (f : X → ℝ) y ∂μ :=
    ⟨(hL2 f).toLp _, MemLp.coeFn_toLp _⟩
  have hclaim : ∀ g : Lp ℝ 2 μ,
      inner ℝ (ContinuousLinearMap.adjoint T f) g = inner ℝ hfL g := by
    intro g
    have hRHS' : inner ℝ hfL g = ∫ z, (∫ y, K y z * (f : X → ℝ) y ∂μ) * (g : X → ℝ) z ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hfcoe] with z hz
      simp only [hz]
      simp [mul_comm]
    rw [ContinuousLinearMap.adjoint_inner_left T g f, ← real_inner_comm f (T g),
      op_inner_eq_integral hT g f (hint g f), hRHS']
    rw [integral_prod_symm (fun p : X × X => K p.1 p.2 * (g : X → ℝ) p.2 * (f : X → ℝ) p.1)
      (hint g f)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hv : inner ℝ (ContinuousLinearMap.adjoint T f - hfL) (ContinuousLinearMap.adjoint T f - hfL)
      = 0 := by
    rw [inner_sub_left, hclaim, sub_self]
  have key : ContinuousLinearMap.adjoint T f = hfL :=
    sub_eq_zero.mp (inner_self_eq_zero.mp hv)
  filter_upwards [hfcoe] with z hz
  rw [key]
  simp only [hz]

/-- Cauchy–Schwarz for a section in `L²`: `(∫ c f)² ≤ (∫ c²) ‖f‖²`. -/
theorem op_cs_bound {μ : Measure X} {c : X → ℝ} (hc : MemLp c 2 μ) (f : Lp ℝ 2 μ) :
    (∫ y, c y * (f : X → ℝ) y ∂μ) ^ 2 ≤ (∫ y, c y ^ 2 ∂μ) * ‖f‖ ^ 2 := by
  set s := hc.toLp c with hs
  have e1 : ∫ y, c y * (f : X → ℝ) y ∂μ = inner ℝ s f := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    rw [hy]
    simp [mul_comm]
  have e2 : ∫ y, c y ^ 2 ∂μ = ‖s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    rw [hy]
    simp [sq]
  rw [e1, e2]
  have h1 := abs_real_inner_le_norm s f
  have h2 : (inner ℝ s f) ^ 2 ≤ (‖s‖ * ‖f‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (inner ℝ s f) ^ 2 ≤ (‖s‖ * ‖f‖) ^ 2 := h2
    _ = ‖s‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _

/-- For a Hilbert–Schmidt kernel, `z ↦ ∫ K(y,z) f(y) dμ(y)` lies in `L²(μ)`. -/
theorem op_memLp_transpose_hs {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hK : IsHilbertSchmidtKernel μ K) (f : Lp ℝ 2 μ) :
    MemLp (fun z => ∫ y, K y z * (f : X → ℝ) y ∂μ) 2 μ := by
  have hKT : MemLp (fun p : X × X => K p.2 p.1) 2 (μ.prod μ) :=
    hK.comp_measurePreserving Measure.measurePreserving_swap
  have hsec : ∀ᵐ z ∂μ, MemLp (fun y => K y z) 2 μ :=
    op_ae_memLp_section (K := fun z y => K y z) hKT
  have hK2 : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK.integrable_sq
  have hsq : Integrable (fun z => ∫ y, K y z ^ 2 ∂μ) μ := hK2.swap.integral_prod_left
  have hmeas : AEStronglyMeasurable (fun z => ∫ y, K y z * (f : X → ℝ) y ∂μ) μ :=
    AEStronglyMeasurable.integral_prod_right'
      (f := fun p : X × X => K p.2 p.1 * (f : X → ℝ) p.2)
      (hKT.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd)
  have hpt : ∀ᵐ z ∂μ, (∫ y, K y z * (f : X → ℝ) y ∂μ) ^ 2
      ≤ (∫ y, K y z ^ 2 ∂μ) * ‖f‖ ^ 2 := by
    filter_upwards [hsec] with z hz
    exact op_cs_bound hz f
  have hint : Integrable (fun z => (∫ y, K y z * (f : X → ℝ) y ∂μ) ^ 2) μ := by
    refine Integrable.mono' (hsq.mul_const (‖f‖ ^ 2)) (hmeas.pow 2) ?_
    filter_upwards [hpt] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz
  exact (memLp_two_iff_integrable_sq hmeas).2 hint

/-- **Task 3a proof.** Hilbert–Schmidt adjoint kernel representation. -/
theorem representsIntegralOperator_adjoint_of_hilbertSchmidt_proof {μ : Measure Phase} [SFinite μ]
    {K : Phase → Phase → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (transposedKernel K) (T†) :=
  op_adjoint_of_integrable (fun f => op_memLp_transpose_hs hK f)
    (fun f g => op_integrable_kernel_mul hK f g) hT

/-- Column Schur bound for lintegrals: `∫⁻ K(x,y)·u(y) ≤ C ∫⁻ u`. -/
theorem op_schur_col {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (C : NNReal)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ C) (u : X → ENNReal) (hu : AEMeasurable u μ) :
    ∫⁻ p, ‖K p.1 p.2‖ₑ * u p.2 ∂(μ.prod μ) ≤ C * ∫⁻ y, u y ∂μ := by
  have hm : Measurable (fun p : X × X => ‖K p.1 p.2‖ₑ) := hKm.eNorm
  have hmx : ∀ y, Measurable (fun x => ‖K x y‖ₑ) := fun y =>
    hm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod_symm (fun p : X × X => ‖K p.1 p.2‖ₑ * u p.2) (hm.aemeasurable.mul hu.comp_snd)]
  calc ∫⁻ y, ∫⁻ x, ‖K x y‖ₑ * u y ∂μ ∂μ
      = ∫⁻ y, (∫⁻ x, ‖K x y‖ₑ ∂μ) * u y ∂μ :=
        lintegral_congr fun y => lintegral_mul_const _ (hmx y)
    _ ≤ ∫⁻ y, (C : ENNReal) * u y ∂μ :=
        lintegral_mono_ae (hcol.mono fun y hy => by gcongr)
    _ = C * ∫⁻ y, u y ∂μ := lintegral_const_mul'' _ hu

/-- Row Schur bound for lintegrals: `∫⁻ K(x,y)·u(x) ≤ C ∫⁻ u`. -/
theorem op_schur_row {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (C : NNReal)
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ C) (u : X → ENNReal) (hu : AEMeasurable u μ) :
    ∫⁻ p, ‖K p.1 p.2‖ₑ * u p.1 ∂(μ.prod μ) ≤ C * ∫⁻ x, u x ∂μ := by
  have hm : Measurable (fun p : X × X => ‖K p.1 p.2‖ₑ) := hKm.eNorm
  have hmy : ∀ x, Measurable (fun y => ‖K x y‖ₑ) := fun x =>
    hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod (fun p : X × X => ‖K p.1 p.2‖ₑ * u p.1) (hm.aemeasurable.mul hu.comp_fst)]
  calc ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * u x ∂μ ∂μ
      = ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ∂μ) * u x ∂μ :=
        lintegral_congr fun x => lintegral_mul_const _ (hmy x)
    _ ≤ ∫⁻ x, (C : ENNReal) * u x ∂μ :=
        lintegral_mono_ae (hrow.mono fun x hx => by gcongr)
    _ = C * ∫⁻ x, u x ∂μ := lintegral_const_mul'' _ hu

/-- Pointwise AM–GM used for the Schur majorant. -/
theorem op_enorm_mul_le (a b : ℝ) :
    ‖a‖ₑ * ‖b‖ₑ ≤ ENNReal.ofReal (a ^ 2) + ENNReal.ofReal (b ^ 2) := by
  rw [← ENNReal.ofReal_add (sq_nonneg a) (sq_nonneg b), Real.eNorm_eq_ofReal_abs a,
    Real.eNorm_eq_ofReal_abs b, ← ENNReal.ofReal_mul (abs_nonneg a)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

/-- For a Schur kernel, `K(x,y) f(y) g(x)` is integrable on `μ.prod μ` for `f, g ∈ L²`. -/
theorem op_integrable_schur_mul {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K))
    (hrow' : ∃ C : NNReal, ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ C)
    (hcol' : ∃ C : NNReal, ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ C)
    (f g : Lp ℝ 2 μ) :
    Integrable (fun p : X × X => K p.1 p.2 * f p.2 * g p.1) (μ.prod μ) := by
  obtain ⟨C, hrow⟩ := hrow'
  obtain ⟨C', hcol⟩ := hcol'
  have hf2 : AEMeasurable (fun y => ENNReal.ofReal ((f : X → ℝ) y ^ 2)) μ :=
    ((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2).ennreal_ofReal
  have hg2 : AEMeasurable (fun y => ENNReal.ofReal ((g : X → ℝ) y ^ 2)) μ :=
    ((Lp.aestronglyMeasurable g).aemeasurable.pow_const 2).ennreal_ofReal
  have hfin_f : ∫⁻ y, ENNReal.ofReal ((f : X → ℝ) y ^ 2) ∂μ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq
      (ae_of_all _ fun y => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hfin_g : ∫⁻ y, ENNReal.ofReal ((g : X → ℝ) y ^ 2) ∂μ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).integrable_sq
      (ae_of_all _ fun y => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hKa : AEStronglyMeasurable (fun p : X × X => |K p.1 p.2|) (μ.prod μ) :=
    (continuous_abs.measurable.comp hKm).aestronglyMeasurable
  have hG1 : Integrable (fun p : X × X => |K p.1 p.2| * (f : X → ℝ) p.2 ^ 2) (μ.prod μ) := by
    refine ⟨hKa.mul ((Lp.aestronglyMeasurable f).comp_snd.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have e : ∀ p : X × X, ENNReal.ofReal (|K p.1 p.2| * (f : X → ℝ) p.2 ^ 2)
        = ‖K p.1 p.2‖ₑ * ENNReal.ofReal ((f : X → ℝ) p.2 ^ 2) := by
      intro p
      rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
    simp only [e]
    calc ∫⁻ p, ‖K p.1 p.2‖ₑ * ENNReal.ofReal ((f : X → ℝ) p.2 ^ 2) ∂(μ.prod μ)
        ≤ (C' : ENNReal) * ∫⁻ y, ENNReal.ofReal ((f : X → ℝ) y ^ 2) ∂μ :=
          op_schur_col hKm C' hcol _ hf2
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hfin_f
  have hG2 : Integrable (fun p : X × X => |K p.1 p.2| * (g : X → ℝ) p.1 ^ 2) (μ.prod μ) := by
    refine ⟨hKa.mul ((Lp.aestronglyMeasurable g).comp_fst.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have e : ∀ p : X × X, ENNReal.ofReal (|K p.1 p.2| * (g : X → ℝ) p.1 ^ 2)
        = ‖K p.1 p.2‖ₑ * ENNReal.ofReal ((g : X → ℝ) p.1 ^ 2) := by
      intro p
      rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
    simp only [e]
    calc ∫⁻ p, ‖K p.1 p.2‖ₑ * ENNReal.ofReal ((g : X → ℝ) p.1 ^ 2) ∂(μ.prod μ)
        ≤ (C : ENNReal) * ∫⁻ x, ENNReal.ofReal ((g : X → ℝ) x ^ 2) ∂μ :=
          op_schur_row hKm C hrow _ hg2
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hfin_g
  have hFm : AEStronglyMeasurable (fun p : X × X => K p.1 p.2 * (f : X → ℝ) p.2 * (g : X → ℝ) p.1)
      (μ.prod μ) :=
    (hKm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).mul
      (Lp.aestronglyMeasurable g).comp_fst
  refine Integrable.mono' (hG1.add hG2) hFm (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |(f : X → ℝ) p.2| * |(g : X → ℝ) p.1| ≤ (f : X → ℝ) p.2 ^ 2 + (g : X → ℝ) p.1 ^ 2 := by
    nlinarith [sq_abs ((f : X → ℝ) p.2), sq_abs ((g : X → ℝ) p.1),
      sq_nonneg (|(f : X → ℝ) p.2| - |(g : X → ℝ) p.1|)]
  calc |K p.1 p.2| * |(f : X → ℝ) p.2| * |(g : X → ℝ) p.1|
      = |K p.1 p.2| * (|(f : X → ℝ) p.2| * |(g : X → ℝ) p.1|) := by ring
    _ ≤ |K p.1 p.2| * ((f : X → ℝ) p.2 ^ 2 + (g : X → ℝ) p.1 ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (|K p.1 p.2| * (f : X → ℝ) p.2 ^ 2 + |K p.1 p.2| * (g : X → ℝ) p.1 ^ 2) := by ring

/-- Cauchy–Schwarz for lintegrals (no integrability needed):
`(∫⁻ a b)² ≤ (∫⁻ a)(∫⁻ a b²)`. -/
theorem op_lintegral_cs {μ : Measure X} {a b : X → ENNReal}
    (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun x => a x ^ (1 / 2 : ℝ)) (g := fun x => a x ^ (1 / 2 : ℝ) * b x)
    (ha.pow_const _) ((ha.pow_const _).mul hb)
  have e1 : ∀ x, (a x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e2 : ∀ x, (a x ^ (1 / 2 : ℝ) * b x) ^ (2 : ℝ) = a x * b x ^ 2 := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e1, ENNReal.rpow_two]
  have e3 : ∀ x, a x ^ (1 / 2 : ℝ) * (a x ^ (1 / 2 : ℝ) * b x) = a x * b x := fun x => by
    have hh : a x ^ (1 / 2 : ℝ) * a x ^ (1 / 2 : ℝ) = a x :=
      calc a x ^ (1 / 2 : ℝ) * a x ^ (1 / 2 : ℝ) = (a x ^ (1 / 2 : ℝ)) ^ 2 := (sq _).symm
        _ = a x := by rw [← ENNReal.rpow_two]; exact e1 x
    rw [← mul_assoc, hh]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  have hX : ∀ x : X, True := fun _ => trivial
  calc (∫⁻ x, a x * b x ∂μ) ^ 2
      ≤ ((∫⁻ x, a x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, a x * b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = (∫⁻ x, a x ∂μ) * ∫⁻ x, a x * b x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- `‖a‖ₑ ^ 2 = ofReal (a ^ 2)` for real `a`. -/
theorem op_enorm_sq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg a), sq_abs]

/-- For a Schur kernel, `z ↦ ∫ K(y,z) f(y) dμ(y)` lies in `L²(μ)`. -/
theorem op_schur_hL2 {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (C : NNReal)
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ C) (C' : NNReal)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ C') (f : Lp ℝ 2 μ) :
    MemLp (fun z => ∫ y, K y z * (f : X → ℝ) y ∂μ) 2 μ := by
  have hfm : AEMeasurable (fun y => ‖(f : X → ℝ) y‖ₑ) μ :=
    (Lp.aestronglyMeasurable f).eNorm
  have hu : AEMeasurable (fun y => ‖(f : X → ℝ) y‖ₑ ^ 2) μ := hfm.pow_const 2
  have hfin : ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ < ⊤ := by
    simp only [op_enorm_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq
      (ae_of_all _ fun y => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hKs : Measurable (fun p : X × X => ‖K p.2 p.1‖ₑ) := (hKm.comp measurable_swap).eNorm
  have hG : AEMeasurable (fun p : X × X => ‖K p.2 p.1‖ₑ * ‖(f : X → ℝ) p.2‖ₑ ^ 2) (μ.prod μ) :=
    hKs.aemeasurable.mul hu.comp_snd
  have hB : ∫⁻ z, ∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ ∂μ
      ≤ C * ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ := by
    calc ∫⁻ z, ∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ ∂μ
        = ∫⁻ p, ‖K p.2 p.1‖ₑ * ‖(f : X → ℝ) p.2‖ₑ ^ 2 ∂(μ.prod μ) :=
          (lintegral_prod _ hG).symm
      _ = ∫⁻ p, ‖K p.1 p.2‖ₑ * ‖(f : X → ℝ) p.1‖ₑ ^ 2 ∂(μ.prod μ) :=
          (lintegral_prod_swap (fun p : X × X => ‖K p.2 p.1‖ₑ * ‖(f : X → ℝ) p.2‖ₑ ^ 2)).symm
      _ ≤ C * ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ := op_schur_row hKm C hrow _ hu
  have hpt : ∀ᵐ z ∂μ, ‖∫ y, K y z * (f : X → ℝ) y ∂μ‖ₑ ^ 2
      ≤ C' * ∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ := by
    filter_upwards [hcol] with z hz
    have hnorm : ‖∫ y, K y z * (f : X → ℝ) y ∂μ‖ₑ
        ≤ ∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ∂μ :=
      (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => eNorm_mul _ _)
    have hmz : AEMeasurable (fun y => ‖K y z‖ₑ) μ :=
      ((hKm.comp (measurable_id.prodMk measurable_const)).eNorm).aemeasurable
    calc ‖∫ y, K y z * (f : X → ℝ) y ∂μ‖ₑ ^ 2
        ≤ (∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ∂μ) ^ 2 := pow_le_pow_left₀ zero_le hnorm 2
      _ ≤ (∫⁻ y, ‖K y z‖ₑ ∂μ) * ∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ :=
          op_lintegral_cs hmz hfm
      _ ≤ C' * ∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ := by gcongr
  have hKT : AEStronglyMeasurable (fun p : X × X => K p.2 p.1) (μ.prod μ) :=
    (hKm.comp measurable_swap).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun z => ∫ y, K y z * (f : X → ℝ) y ∂μ) μ :=
    AEStronglyMeasurable.integral_prod_right'
      (f := fun p : X × X => K p.2 p.1 * (f : X → ℝ) p.2)
      (hKT.mul (Lp.aestronglyMeasurable f).comp_snd)
  refine (memLp_two_iff_integrable_sq hmeas).2 ⟨hmeas.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)]
  simp only [← op_enorm_sq]
  calc ∫⁻ z, ‖∫ y, K y z * (f : X → ℝ) y ∂μ‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ z, (C' * ∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ) ∂μ := lintegral_mono_ae hpt
    _ = C' * ∫⁻ z, ∫⁻ y, ‖K y z‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ C' * (C * ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ) := by gcongr
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin)

/-- **Task 3b proof.** Adjoint kernel representation through the Schur bounds. -/
theorem representsIntegralOperator_adjoint_proof {μ : Measure Phase} [SFinite μ]
    {K : Phase → Phase → ℝ} (hK : IsSchurKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (transposedKernel K) (T†) := by
  obtain ⟨C, hrow⟩ := hK.row
  obtain ⟨C', hcol⟩ := hK.column
  exact op_adjoint_of_integrable (fun f => op_schur_hL2 hK.measurable C hrow C' hcol f)
    (fun f g => op_integrable_schur_mul hK.measurable ⟨C, hrow⟩ ⟨C', hcol⟩ f g) hT

end RieszChaos.Proofs
