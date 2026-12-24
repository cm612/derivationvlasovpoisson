module

public import RieszChaos.Setting.C2Linearised
public import RieszChaos.Setting.C2Profile
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.Centring
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import RieszChaos.Setting.Linearised

/-!
# General Schur test for integral operators (task 3)

For a measurable real kernel `K` with finite Schur row and column bounds, the integral
operator `(T f)(x) = ∫ K(x,y) f(y) dμ(y)` is a bounded operator on `L²(μ)` with
`‖T‖² ≤ C_row C_col`, and it represents `K` (TeX 176–181).
-/

@[expose] public section

namespace RieszChaos.Proofs

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- Pointwise Cauchy–Schwarz for the integral `∫ K(x,y) f(y) dμ(y)`:
`|∫ K(x,y) f(y)|² ≤ (∫ |K(x,y)|) (∫ |K(x,y)| f(y)²)` (no integrability needed). -/
theorem pr_schur_pointwise {μ : Measure X} {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (f : X → ℝ) (hf : AEMeasurable f μ) (x : X) :
    ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ≤
      (∫⁻ y, ‖K x y‖ₑ ∂μ) * ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ := by
  have hmx : AEMeasurable (fun y => ‖K x y‖ₑ) μ :=
    ((hKm.comp (measurable_const.prodMk measurable_id)).eNorm).aemeasurable
  have hnorm : ‖∫ y, K x y * f y ∂μ‖ₑ ≤ ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ :=
    (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => eNorm_mul _ _)
  calc ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2
      ≤ (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 := pow_le_pow_left₀ zero_le hnorm 2
    _ ≤ (∫⁻ y, ‖K x y‖ₑ ∂μ) * ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ :=
        op_lintegral_cs hmx hf.enorm

/-- Integrated Schur bound: `∫⁻ |∫ K(x,y) f(y)|² dx ≤ C_row C_col ∫⁻ |f|²`. -/
theorem pr_schur_lintegral_sq {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc)
    (f : X → ℝ) (hf : AEMeasurable f μ) :
    ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ ≤ Cr * (Cc * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) := by
  have hF : AEMeasurable (fun p : X × X => ‖K p.1 p.2‖ₑ * ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
    hKm.eNorm.aemeasurable.mul ((hf.enorm.pow_const 2).comp_snd)
  calc ∫⁻ x, ‖∫ y, K x y * f y ∂μ‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ x, (Cr : ℝ≥0∞) * ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ :=
        lintegral_mono_ae (hrow.mono fun x hx =>
          (pr_schur_pointwise hKm f hf x).trans (by gcongr))
    _ = (Cr : ℝ≥0∞) * ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ = (Cr : ℝ≥0∞) * ∫⁻ p, ‖K p.1 p.2‖ₑ * ‖f p.2‖ₑ ^ 2 ∂(μ.prod μ) := by
        rw [lintegral_prod _ hF]
    _ ≤ (Cr : ℝ≥0∞) * ((Cc : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (op_schur_col hKm Cc hcol (fun y => ‖f y‖ₑ ^ 2)
          (hf.enorm.pow_const 2)) zero_le

/-- The squared `L²` mass of an `L²` function is finite (TeX 172–180). -/
theorem pr_lp_sq_lt_top {μ : Measure X} (f : Lp ℝ 2 μ) :
    ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ < ⊤ := by
  have hfin : ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ < ⊤ := by
    simp only [op_enorm_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq
      (ae_of_all _ fun y => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact hfin

/-- For a row-Schur kernel, the row sections of `K(x,·) f(·)` are integrable for a.e. `x`
when `f ∈ L²(μ)` (TeX 172–180). -/
theorem pr_schur_integrable_ae {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc)
    (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => K x y * (f : X → ℝ) y) μ := by
  have hfa : AEStronglyMeasurable (f : X → ℝ) μ := Lp.aestronglyMeasurable f
  have hF : AEMeasurable (fun p : X × X => ‖K p.1 p.2‖ₑ * ‖(f : X → ℝ) p.2‖ₑ ^ 2) (μ.prod μ) :=
    hKm.eNorm.aemeasurable.mul ((hfa.enorm.pow_const 2).comp_snd)
  have hint : ∫⁻ x, ∫⁻ y, ‖K x y‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ ∂μ < ⊤ := by
    rw [← lintegral_prod _ hF]
    exact lt_of_le_of_lt (op_schur_col hKm Cc hcol _ (hfa.enorm.pow_const 2))
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (pr_lp_sq_lt_top f))
  have hfinx : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ < ⊤ :=
    ae_lt_top' hF.lintegral_prod_right' hint.ne
  filter_upwards [hrow, hfinx] with x hr hx
  have hmx : AEMeasurable (fun y => ‖K x y‖ₑ) μ :=
    ((hKm.comp (measurable_const.prodMk measurable_id)).eNorm).aemeasurable
  have hcs := op_lintegral_cs hmx hfa.enorm
  have hA : ∫⁻ y, ‖K x y‖ₑ ∂μ < ⊤ := lt_of_le_of_lt hr ENNReal.coe_lt_top
  have hX : ∫⁻ y, ‖K x y‖ₑ * ‖(f : X → ℝ) y‖ₑ ∂μ < ⊤ := by
    by_contra hcon
    push_neg at hcon
    have h2 : (∫⁻ y, ‖K x y‖ₑ * ‖(f : X → ℝ) y‖ₑ ∂μ) ^ 2 = ⊤ := by
      rw [top_le_iff.1 hcon]; exact ENNReal.top_pow two_ne_zero
    have hlt : (∫⁻ y, ‖K x y‖ₑ ∂μ) * ∫⁻ y, ‖K x y‖ₑ * ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ < ⊤ :=
      ENNReal.mul_lt_top hA hx
    rw [h2] at hcs
    exact absurd (lt_of_le_of_lt hcs hlt) (by simp)
  refine ⟨(hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul hfa, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [eNorm_mul] using hX

/-- The integral section `x ↦ ∫ K(x,y) f(y) dμ(y)` of an `L²` function. -/
noncomputable def pr_schurFun {μ : Measure X} (K : X → X → ℝ) (f : Lp ℝ 2 μ) : X → ℝ :=
  fun x => ∫ y, K x y * (f : X → ℝ) y ∂μ

theorem pr_schurFun_aesm {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) (f : Lp ℝ 2 μ) :
    AEStronglyMeasurable (pr_schurFun K f) μ := by
  have hF : AEStronglyMeasurable (fun p : X × X => K p.1 p.2 * (f : X → ℝ) p.2) (μ.prod μ) :=
    hKm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd
  exact hF.integral_prod_right'

theorem pr_schurFun_memLp {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc) (f : Lp ℝ 2 μ) :
    MemLp (pr_schurFun K f) 2 μ := by
  refine (memLp_two_iff_integrable_sq (pr_schurFun_aesm hKm f)).2
    ⟨(pr_schurFun_aesm hKm f).pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)]
  simp only [← op_enorm_sq]
  refine lt_of_le_of_lt (pr_schur_lintegral_sq hKm hrow hcol (f : X → ℝ)
    (Lp.aestronglyMeasurable f).aemeasurable) ?_
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (pr_lp_sq_lt_top f))

theorem pr_schurFun_congr {μ : Measure X} {K : X → X → ℝ} (f f' : Lp ℝ 2 μ)
    (h : (f : X → ℝ) =ᵐ[μ] (f' : X → ℝ)) : pr_schurFun K f = pr_schurFun K f' := by
  funext x
  unfold pr_schurFun
  exact integral_congr_ae (h.mono fun y hy => by dsimp only; rw [hy])

theorem pr_schurFun_add {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc) (f f' : Lp ℝ 2 μ) :
    pr_schurFun K (f + f') =ᵐ[μ] pr_schurFun K f + pr_schurFun K f' := by
  filter_upwards [pr_schur_integrable_ae hKm hrow hcol f,
    pr_schur_integrable_ae hKm hrow hcol f'] with x hf hf'
  have hsum : (fun y => K x y * ((f + f' : Lp ℝ 2 μ) : X → ℝ) y) =ᵐ[μ]
      fun y => K x y * (f : X → ℝ) y + K x y * (f' : X → ℝ) y := by
    filter_upwards [Lp.coeFn_add f f'] with y hy
    rw [hy, Pi.add_apply, mul_add]
  show ∫ y, K x y * ((f + f' : Lp ℝ 2 μ) : X → ℝ) y ∂μ =
    (∫ y, K x y * (f : X → ℝ) y ∂μ) + ∫ y, K x y * (f' : X → ℝ) y ∂μ
  rw [integral_congr_ae hsum, integral_add hf hf']

theorem pr_schurFun_smul {μ : Measure X} {K : X → X → ℝ} (c : ℝ) (f : Lp ℝ 2 μ) :
    pr_schurFun K (c • f) = c • pr_schurFun K f := by
  funext x
  have hae : (fun y => K x y * ((c • f : Lp ℝ 2 μ) : X → ℝ) y) =ᵐ[μ]
      fun y => c * (K x y * (f : X → ℝ) y) := by
    filter_upwards [Lp.coeFn_smul c f] with y hy
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    ring
  show ∫ y, K x y * ((c • f : Lp ℝ 2 μ) : X → ℝ) y ∂μ =
    c • ∫ y, K x y * (f : X → ℝ) y ∂μ
  rw [integral_congr_ae hae, integral_const_mul, smul_eq_mul]

theorem pr_eLpNorm_sq {μ : Measure X} (F : X → ℝ) (hF : MemLp F 2 μ) :
    (eLpNorm F 2 μ).toReal ^ 2 = (∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ).toReal := by
  have key := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hF.aestronglyMeasurable
  norm_num [ENNReal.rpow_two] at key
  rw [← ENNReal.toReal_pow, key]

theorem pr_norm_toLp {μ : Measure X} (F : X → ℝ) (hF : MemLp F 2 μ) :
    ‖hF.toLp F‖ = (eLpNorm F 2 μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hF)]

/-- The Schur linear map `f ↦ (x ↦ ∫ K(x,y) f(y) dμ(y))` on `L²(μ)`. -/
noncomputable def pr_schurLinear {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (pr_schurFun_memLp hKm hrow hcol f).toLp (pr_schurFun K f)
  map_add' f f' := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (pr_schurFun_memLp hKm hrow hcol (f + f')),
      Lp.coeFn_add ((pr_schurFun_memLp hKm hrow hcol f).toLp (pr_schurFun K f))
        ((pr_schurFun_memLp hKm hrow hcol f').toLp (pr_schurFun K f')),
      MemLp.coeFn_toLp (pr_schurFun_memLp hKm hrow hcol f),
      MemLp.coeFn_toLp (pr_schurFun_memLp hKm hrow hcol f'),
      pr_schurFun_add hKm hrow hcol f f'] with x h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, Pi.add_apply, h3, h4]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (pr_schurFun_memLp hKm hrow hcol (c • f)),
      Lp.coeFn_smul c ((pr_schurFun_memLp hKm hrow hcol f).toLp (pr_schurFun K f)),
      MemLp.coeFn_toLp (pr_schurFun_memLp hKm hrow hcol f)] with x h1 h2 h3
    rw [h1, RingHom.id_apply, pr_schurFun_smul, Pi.smul_apply, h2, Pi.smul_apply, h3]

theorem pr_schurLinear_bound {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc) (f : Lp ℝ 2 μ) :
    ‖pr_schurLinear hKm hrow hcol f‖ ≤ Real.sqrt ((Cr : ℝ) * Cc) * ‖f‖ := by
  have hF := pr_schurFun_memLp hKm hrow hcol f
  have hle := pr_schur_lintegral_sq hKm hrow hcol (f : X → ℝ)
    (Lp.aestronglyMeasurable f).aemeasurable
  have hB : ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ ≠ ⊤ := (pr_lp_sq_lt_top f).ne
  have h1 : ‖pr_schurLinear hKm hrow hcol f‖ ^ 2 ≤ ((Cr : ℝ) * Cc) * ‖f‖ ^ 2 := by
    have e1 : ‖pr_schurLinear hKm hrow hcol f‖ = (eLpNorm (pr_schurFun K f) 2 μ).toReal :=
      pr_norm_toLp _ hF
    have e2 : ‖f‖ = (eLpNorm (f : X → ℝ) 2 μ).toReal := Lp.norm_def f
    rw [e1, e2, pr_eLpNorm_sq _ hF, pr_eLpNorm_sq _ (Lp.memLp f)]
    calc (∫⁻ x, ‖pr_schurFun K f x‖ₑ ^ 2 ∂μ).toReal
        ≤ (Cr * (Cc * ∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
            (ENNReal.mul_ne_top ENNReal.coe_ne_top hB)) hle
      _ = (Cr : ℝ) * (Cc * (∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ).toReal) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
          simp
      _ = ((Cr : ℝ) * Cc) * (∫⁻ y, ‖(f : X → ℝ) y‖ₑ ^ 2 ∂μ).toReal := by ring
  have hs : 0 ≤ Real.sqrt ((Cr : ℝ) * Cc) * ‖f‖ := by positivity
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hs two_ne_zero, mul_pow,
    Real.sq_sqrt (by positivity)]
  exact h1

/-- The bounded Schur operator on `L²(μ)` (Schur test, TeX 176–181). -/
noncomputable def pr_schurOp {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (pr_schurLinear hKm hrow hcol).mkContinuous (Real.sqrt ((Cr : ℝ) * Cc))
    (fun f => pr_schurLinear_bound hKm hrow hcol f)

/-- **General Schur test.** A measurable kernel with finite Schur row and column bounds
defines a bounded operator on `L²(μ)` that represents it (TeX 176–181). -/
theorem pr_schur_exists_operator {μ : Measure X} [SFinite μ] {K : X → X → ℝ}
    (hKm : Measurable (Function.uncurry K)) {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      (T f : X → ℝ) x = ∫ y, K x y * (f : X → ℝ) y ∂μ := by
  refine ⟨pr_schurOp hKm hrow hcol, fun f => ?_⟩
  have hc : (pr_schurOp hKm hrow hcol f : X → ℝ) =ᵐ[μ] pr_schurFun K f :=
    MemLp.coeFn_toLp (pr_schurFun_memLp hKm hrow hcol f)
  filter_upwards [hc] with x hx
  exact hx

/-- The velocity score `ψ_t` is continuous in the phase variable (Lipschitz bound). -/
theorem pr_score_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => velocityScore f t z) := by
  obtain ⟨L, _, hL⟩ := h.score_boundedLipschitz.lipschitz
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  have hd : Continuous fun z : Phase => phaseDist z z0 := by
    unfold phaseDist phaseNorm phaseNormSq
    fun_prop
  have h0 : phaseDist z0 z0 = 0 := by simp [phaseDist, phaseNorm, phaseNormSq]
  have hlim : Filter.Tendsto (fun z : Phase => L * phaseDist z z0) (nhds z0) (nhds 0) := by
    have := (hd.const_mul L).tendsto z0
    simpa [h0] using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) hlim
  exact hL t ht z z0

/-- Uniform bound on the velocity score (TeX 111–112). -/
theorem pr_score_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B :=
  h.score_boundedLipschitz.bounded

/-- Pointwise bound of the regularised linearised kernel: `|T_t^R(w,w')| ≤ B (2 R^{-α})`. -/
theorem pr_reg_linearised_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z : Phase, ‖velocityScore f t z‖ ≤ B) (w w' : Phase) :
    ‖regularisedLinearisedKernel α χ R f t w w'‖ ≤ B * (R ^ (-α) + R ^ (-α)) := by
  unfold regularisedLinearisedKernel regularisedForceKernel
  refine (norm_inner_le_norm _ _).trans ?_
  have hK := pr_regKernel_bound hα hχ hR (position w - position w')
  have hE := pr_kernel_field_bound h ht (fun y => pr_regKernel_bound hα hχ hR y) (position w)
  exact mul_le_mul (hB w) ((norm_sub_le _ _).trans (add_le_add hK hE)) (norm_nonneg _) hB0

/-- Measurability of the regularised pulled-back kernel in the pair `(z, z')`. -/
theorem pr_reg_pulled_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (regularisedPulledBackKernel α χ R f Φ t)) := by
  have hKm := pr_regKernel_measurable (α := α) hχ hR
  have hΦ : Measurable (Φ t 0) := (hframe.pushes_measure t ht).measurable
  have hψ := (pr_score_continuous h ht).measurable
  have hp1 : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have h1 : Measurable (fun p : Phase × Phase => regularisedKernel α χ R (p.1.1 - p.2.1)) :=
    hKm.comp (hp1.sub hp2)
  have h2 : Measurable (fun p : Phase × Phase => regularisedRieszField α χ R f t p.1.1) :=
    (pr_kernel_field_measurable h ht hKm).comp hp1
  have hF : Measurable (fun p : Phase × Phase => regularisedForceKernel α χ R f t p.1 p.2) :=
    h1.sub h2
  have hcomp : Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel α χ R f t (Φ t 0 p.1) (Φ t 0 p.2)) := by
    have hG := hF.comp ((hΦ.comp measurable_fst).prodMk (hΦ.comp measurable_snd))
    exact Measurable.inner (hψ.comp (hΦ.comp measurable_fst)) hG
  exact hcomp

/-- A kernel bounded by `M` has uniform row mass `≤ M` on a probability space. -/
theorem pr_bounded_row {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ} {M : ℝ}
    (hK : ∀ z z', ‖K z z'‖ ≤ M) (z : X) :
    ∫⁻ z', ‖K z z'‖ₑ ∂μ ≤ ((Real.toNNReal M : NNReal) : ENNReal) := by
  calc ∫⁻ z', ‖K z z'‖ₑ ∂μ ≤ ∫⁻ _z', ENNReal.ofReal M ∂μ :=
        lintegral_mono fun z' => by
          rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (by rw [← Real.norm_eq_abs]; exact hK z z')
    _ = ((Real.toNNReal M : NNReal) : ENNReal) := by
        rw [lintegral_const, measure_univ, mul_one]; rfl

/-- A kernel bounded by `M` has uniform column mass `≤ M` on a probability space. -/
theorem pr_bounded_col {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ} {M : ℝ}
    (hK : ∀ z z', ‖K z z'‖ ≤ M) (z' : X) :
    ∫⁻ z, ‖K z z'‖ₑ ∂μ ≤ ((Real.toNNReal M : NNReal) : ENNReal) := by
  calc ∫⁻ z, ‖K z z'‖ₑ ∂μ ≤ ∫⁻ _z, ENNReal.ofReal M ∂μ :=
        lintegral_mono fun z => by
          rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (by rw [← Real.norm_eq_abs]; exact hK z z')
    _ = ((Real.toNNReal M : NNReal) : ENNReal) := by
        rw [lintegral_const, measure_univ, mul_one]; rfl

/-- **Bounded regularised pulled-back operator (frozen statement proved).** For `χ` a smooth
cutoff, `R > 0` and `t ∈ [0,T+1]`, the regularised pulled-back kernel defines a bounded integral
operator on `L²(f_0 dz)` (TeX 389–393). -/
theorem exists_regularisedPulledBackOperator_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      RepresentsRegularisedPulledBackKernelsOn α χ R f Φ (profileTimeInterval T) Tfam := by
  have : IsProbabilityMeasure (vlasovMeasure f 0) := C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  have hex : ∀ t : ℝ, ∃ T' : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      t ∈ profileTimeInterval T →
        RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f Φ t) T' := by
    intro t
    by_cases ht : t ∈ profileTimeInterval T
    · obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase
      have hM0 : 0 ≤ B * (R ^ (-α) + R ^ (-α)) :=
        mul_nonneg hB0 (by positivity)
      have hK : ∀ z z' : Phase, ‖regularisedPulledBackKernel α χ R f Φ t z z'‖ ≤
          B * (R ^ (-α) + R ^ (-α)) := fun z z' =>
        pr_reg_linearised_bound hbase hα hχ hR ht hB0 (hB t ht) (Φ t 0 z) (Φ t 0 z')
      obtain ⟨T', hT'⟩ := pr_schur_exists_operator
        (pr_reg_pulled_measurable hbase hχ hR hframe ht)
        (Cr := Real.toNNReal (B * (R ^ (-α) + R ^ (-α))))
        (Cc := Real.toNNReal (B * (R ^ (-α) + R ^ (-α))))
        (Filter.Eventually.of_forall (pr_bounded_row (μ := vlasovMeasure f 0) hK))
        (Filter.Eventually.of_forall (pr_bounded_col (μ := vlasovMeasure f 0) hK))
      exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Tfam hTfam using hex
  exact ⟨Tfam, fun t ht => hTfam t ht⟩

/-- The local part `q(h) = ‖K(h)‖ 1_{‖h‖<1}` of the Riesz kernel (TeX 75). -/
noncomputable def pr_q (α : ℝ) (h : Pos) : ℝ :=
  Set.indicator (Metric.ball (0 : Pos) 1) (fun y => ‖rieszKernel α y‖) h

theorem pr_q_measurable (α : ℝ) : Measurable (pr_q α) :=
  (pr_rieszKernel_measurable α).norm.indicator measurableSet_ball

theorem pr_q_nonneg (α : ℝ) (h : Pos) : 0 ≤ pr_q α h := by
  unfold pr_q
  exact Set.indicator_nonneg (fun y _ => norm_nonneg _) h

theorem pr_q_integrable {α : ℝ} (hα : IsRieszExponent α) :
    Integrable (pr_q α) (volume : Measure Pos) := by
  have hloc : IntegrableOn (rieszKernel α) (Metric.ball (0 : Pos) 1) := by
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (μ := volume) (f := rieszKernel α)
      (C := 1) (by simp) (by simp; exact hα.2) ?_ ?_
    · exact Filter.Eventually.of_forall fun y => by simpa using pr_norm_riesz_le hα y
    · exact (pr_rieszKernel_measurable α).aestronglyMeasurable
  exact (integrable_indicator_iff measurableSet_ball).2 hloc.norm

/-- `‖K(h)‖ ≤ q(h) + 1` pointwise. -/
theorem pr_norm_le_q_add_one {α : ℝ} (hα : IsRieszExponent α) (y : Pos) :
    ‖rieszKernel α y‖ ≤ pr_q α y + 1 := by
  unfold pr_q
  by_cases hy : y ∈ Metric.ball (0 : Pos) 1
  · rw [Set.indicator_of_mem hy]
    linarith [norm_nonneg (rieszKernel α y)]
  · rw [Set.indicator_of_notMem hy]
    have hy1 : 1 ≤ ‖y‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact not_lt.1 hy
    have hK : ‖rieszKernel α y‖ ≤ 1 :=
      (pr_norm_riesz_le hα y).trans
        (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith [hα.1]))
    linarith

/-- `‖K(-h)‖ = ‖K(h)‖` for the odd Riesz kernel. -/
theorem pr_norm_riesz_neg (α : ℝ) (h : Pos) : ‖rieszKernel α (-h)‖ = ‖rieszKernel α h‖ := by
  unfold rieszKernel
  by_cases hh : h = 0
  · simp [hh]
  · have hh' : -h ≠ 0 := neg_ne_zero.2 hh
    rw [if_neg hh, if_neg hh', norm_smul, norm_smul, norm_neg]

/-- The weight `A(y) = (1+‖y‖)^{-4}` and its `ENNReal` integral are finite. -/
theorem pr_weight_lintegral_lt_top {A : Pos → ℝ} (hA : Integrable A (volume : Measure Pos))
    (hA0 : ∀ y, 0 ≤ A y) : ∫⁻ y, ENNReal.ofReal (A y) ∂(volume : Measure Pos) < ⊤ := by
  rw [← ofReal_integral_eq_lintegral_ofReal hA (Filter.Eventually.of_forall hA0)]
  exact ENNReal.ofReal_lt_top

/-- Uniform `y`-integral bound: `∫⁻ |K(x-y)| c A(y) dy ≤ c · (∫⁻ q + ∫⁻ A)` for every `x`. -/
theorem pr_row_yintegral {α : ℝ} (hα : IsRieszExponent α) {c : ℝ} (hc0 : 0 ≤ c) (x : Pos) :
    ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (c * (1 + ‖y‖) ^ (-(4 : ℝ)))
      ∂(volume : Measure Pos) ≤
    ENNReal.ofReal c * ((∫⁻ y, ENNReal.ofReal (pr_q α y) ∂(volume : Measure Pos)) +
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) := by
  have hA0 : ∀ y : Pos, 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y => Real.rpow_nonneg (by positivity) _
  have hpt : ∀ y : Pos, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
      ENNReal.ofReal (c * (1 + ‖y‖) ^ (-(4 : ℝ))) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (pr_q α (x - y)) +
        ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) := by
    intro y
    have hA1 : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
    have hq : pr_q α (x - y) * (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ pr_q α (x - y) :=
      mul_le_of_le_one_right (pr_q_nonneg α _) hA1
    have hreal : ‖rieszKernel α (x - y)‖ * (c * (1 + ‖y‖) ^ (-(4 : ℝ))) ≤
        c * (pr_q α (x - y) + (1 + ‖y‖) ^ (-(4 : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_right (pr_norm_le_q_add_one hα (x - y)) (hA0 y)
      have h3 := mul_le_mul_of_nonneg_left h1 hc0
      have h4 := mul_le_mul_of_nonneg_left hq hc0
      linarith [show c * ((‖rieszKernel α (x - y)‖) * (1 + ‖y‖) ^ (-(4 : ℝ))) =
        ‖rieszKernel α (x - y)‖ * (c * (1 + ‖y‖) ^ (-(4 : ℝ))) by ring]
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (pr_q_nonneg α _) (hA0 y),
      ← ENNReal.ofReal_mul hc0]
    exact ENNReal.ofReal_le_ofReal hreal
  have htr : ∫⁻ y, ENNReal.ofReal (pr_q α (x - y)) ∂(volume : Measure Pos) =
      ∫⁻ y, ENNReal.ofReal (pr_q α y) ∂(volume : Measure Pos) := by
    simpa using lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
      (fun y => ENNReal.ofReal (pr_q α y)) x
  have hsub : Measurable (fun y : Pos => x - y) := measurable_const.sub measurable_id
  have hmq : Measurable (fun y : Pos => ENNReal.ofReal (pr_q α (x - y))) :=
    ((pr_q_measurable α).comp hsub).ennreal_ofReal
  calc ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (c * (1 + ‖y‖) ^ (-(4 : ℝ)))
        ∂(volume : Measure Pos)
      ≤ ∫⁻ y, ENNReal.ofReal c * (ENNReal.ofReal (pr_q α (x - y)) +
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) ∂(volume : Measure Pos) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (pr_q α (x - y)) ∂(volume : Measure Pos) +
          ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' hmq.aemeasurable]
    _ = ENNReal.ofReal c * ((∫⁻ y, ENNReal.ofReal (pr_q α y) ∂(volume : Measure Pos)) +
          ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) := by
        rw [htr]

theorem pr_ipow4_integrable :
    Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
  integrable_one_add_norm (μ := (volume : Measure Pos))
    (by rw [finrank_euclideanSpace_fin]; norm_num)

/-- Uniform phase-space row bound: `∫ |K(x - y)| dμ_t(y,v)` is bounded uniformly in `x`. -/
theorem pr_phase_row_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    (hα : IsRieszExponent α) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ CK : ENNReal, CK < ⊤ ∧ ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(vlasovMeasure f t) ≤ CK := by
  obtain ⟨C, hC0, hC⟩ := pr_decay_value h
  have hc0 : 0 ≤ C * 2 ^ 8 := mul_nonneg hC0 (by positivity)
  have hA0 : ∀ y : Pos, 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y =>
    Real.rpow_nonneg (by positivity) _
  have hpt : ∀ w : Phase, f t w ≤ C * 2 ^ 8 *
      ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro w
    calc f t w ≤ ‖f t w‖ := Real.le_norm_self _
      _ ≤ C * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          (hC t ht w).trans (mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) hC0)
      _ = C * 2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by ring
  have hq := pr_weight_lintegral_lt_top (pr_q_integrable hα) (pr_q_nonneg α)
  have hA := pr_weight_lintegral_lt_top pr_ipow4_integrable hA0
  refine ⟨ENNReal.ofReal (C * 2 ^ 8) * ((∫⁻ y, ENNReal.ofReal (pr_q α y) ∂(volume : Measure Pos)) +
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
      ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨hq, hA⟩)) hA, fun x => ?_⟩
  have hs : Measurable (fun w : Phase => x - w.1) := measurable_const.sub measurable_fst
  have hmeasK : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - w.1)‖) :=
    ((pr_rieszKernel_measurable α).comp hs).norm.ennreal_ofReal
  have hwd : ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(vlasovMeasure f t) =
      ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase) :=
    lintegral_withDensity_eq_lintegral_mul _ (pr_density_measurable h ht) hmeasK
  have hpw2 : ∀ w : Phase, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ * ENNReal.ofReal (f t w) ≤
      (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro w
    have hK0 := norm_nonneg (rieszKernel α (x - w.1))
    have hA1 : 0 ≤ (1 + ‖w.1‖) ^ (-(4 : ℝ)) := hA0 w.1
    have hA2 : 0 ≤ (1 + ‖w.2‖) ^ (-(4 : ℝ)) := hA0 w.2
    have hkey : ‖rieszKernel α (x - w.1)‖ * f t w ≤
        (‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ)) := by
      calc ‖rieszKernel α (x - w.1)‖ * f t w ≤
            ‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 *
              ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hpt w) hK0
        _ = _ := by ring
    have e1 : ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ * ENNReal.ofReal (f t w) =
        ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ * f t w) := (ENNReal.ofReal_mul hK0).symm
    have e2 : ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
        ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ))) =
        ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) :=
      (ENNReal.ofReal_mul hK0).symm
    have e3 : ENNReal.ofReal (‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) =
        ENNReal.ofReal ((‖rieszKernel α (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ))) :=
      (ENNReal.ofReal_mul (mul_nonneg hK0 (mul_nonneg hc0 hA1))).symm
    rw [e1, e2, e3]
    exact ENNReal.ofReal_le_ofReal hkey
  have hKy : Measurable (fun y : Pos => ENNReal.ofReal ‖rieszKernel α (x - y)‖) :=
    ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).norm.ennreal_ofReal
  have hAy : Measurable (fun y : Pos => ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.mul ((measurable_const.add measurable_norm).pow_const _))).ennreal_ofReal
  have hGv : Measurable (fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  rw [hwd]
  calc ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(volume : Measure Phase)
      = ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ * ENNReal.ofReal (f t w) ∂(volume : Measure Phase) :=
        lintegral_congr fun w => mul_comm _ _
    _ ≤ ∫⁻ w, (ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) ∂(volume : Measure Phase) :=
        lintegral_mono hpw2
    _ = (∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
          ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        lintegral_prod_mul (f := fun y : Pos => ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))))
          (g := fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))))
          (((hKy.mul hAy)).aemeasurable) (hGv.aemeasurable)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pr_row_yintegral hα hc0 x) zero_le

/-- Joint measurability of the linearised kernel. -/
theorem pr_linK_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun p : Phase × Phase => linearisedKernel α f t p.1 p.2) := by
  have hψ : Measurable (fun z : Phase => velocityScore f t z) :=
    (pr_score_continuous h ht).measurable
  have hp1 : Measurable (fun p : Phase × Phase => p.1.1) := measurable_fst.comp measurable_fst
  have hp2 : Measurable (fun p : Phase × Phase => p.2.1) := measurable_fst.comp measurable_snd
  have hF : Measurable (fun p : Phase × Phase => linearisedForceKernel α f t p.1 p.2) := by
    unfold linearisedForceKernel
    exact ((pr_rieszKernel_measurable α).comp (hp1.sub hp2)).sub
      ((pr_field_measurable h ht).comp hp1)
  unfold linearisedKernel
  exact Measurable.inner (hψ.comp measurable_fst) hF

/-- Pointwise bound of the linearised kernel by the Riesz kernel plus the field. -/
theorem pr_linK_norm_le {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} {B M : ℝ}
    (hB : ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hM : ∀ x : Pos, ‖rieszField α f t x‖ ≤ M) (a b : Phase) :
    ‖linearisedKernel α f t a b‖ ≤ B * (‖rieszKernel α (position a - position b)‖ + M) := by
  unfold linearisedKernel linearisedForceKernel
  refine (norm_inner_le_norm _ _).trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a)
  exact mul_le_mul (hB a) ((norm_sub_le _ _).trans (add_le_add le_rfl (hM _)))
    (norm_nonneg _) hB0

/-- The `ℝ≥0∞`-valued bound of the linearised kernel as a function of the second variable. -/
theorem pr_enorm_linK_le {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} {B M : ℝ}
    (hB : ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hM : ∀ x : Pos, ‖rieszField α f t x‖ ≤ M) (hB0 : 0 ≤ B) (a b : Phase) :
    ‖linearisedKernel α f t a b‖ₑ ≤
      ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position a - position b)‖ +
        ENNReal.ofReal (B * M) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  calc ‖linearisedKernel α f t a b‖ₑ = ENNReal.ofReal ‖linearisedKernel α f t a b‖ := by
        rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal (B * (‖rieszKernel α (position a - position b)‖ + M)) :=
        ENNReal.ofReal_le_ofReal (pr_linK_norm_le hB hM a b)
    _ = ENNReal.ofReal (B * ‖rieszKernel α (position a - position b)‖) + ENNReal.ofReal (B * M) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hB0 (norm_nonneg _)) (mul_nonneg hB0 hM0)]
        congr 1
        ring
    _ = ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position a - position b)‖ +
        ENNReal.ofReal (B * M) := by
        rw [ENNReal.ofReal_mul hB0]

/-- `‖K(a - b)‖ = ‖K(b - a)‖` for the Riesz kernel. -/
theorem pr_norm_riesz_sub_comm (α : ℝ) (a b : Pos) :
    ‖rieszKernel α (a - b)‖ = ‖rieszKernel α (b - a)‖ := by
  have := pr_norm_riesz_neg α (a - b)
  rw [neg_sub] at this
  exact this.symm

/-- Uniform row and column bounds of the pulled-back kernel at a fixed time `t`. -/
theorem pr_pulled_bounds {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : C2Profile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ CR : ENNReal, CR < ⊤ ∧
      (∀ z : Phase, ∫⁻ z', ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤ CR) ∧
      (∀ z' : Phase, ∫⁻ z, ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤ CR) := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase
  obtain ⟨M, hM0, hM⟩ := pr_field_bounded hbase
  obtain ⟨CK, hCK, hK⟩ := pr_phase_row_bound hbase hα ht
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  have hprob : IsProbabilityMeasure (vlasovMeasure f t) :=
    hframe.isProbabilityMeasure_vlasovMeasure hprob0 ht
  have hmp := hframe.pushes_measure t ht
  have hfin : ENNReal.ofReal B * CK + ENNReal.ofReal (B * M) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCK, ENNReal.ofReal_lt_top⟩
  have hbound : ∀ x : Pos, ∫⁻ w, (ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (x - position w)‖ +
      ENNReal.ofReal (B * M)) ∂(vlasovMeasure f t) ≤ ENNReal.ofReal B * CK + ENNReal.ofReal (B * M) := by
    intro x
    have hs : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel α (x - position w)‖) :=
      ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm.ennreal_ofReal
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
    gcongr
    exact hK x
  refine ⟨ENNReal.ofReal B * CK + ENNReal.ofReal (B * M), hfin, fun z => ?_, fun z' => ?_⟩
  · have hJ : Measurable (fun w : Phase => (Φ t 0 z, w)) := measurable_const.prodMk measurable_id
    have hg : Measurable (fun w : Phase => ‖linearisedKernel α f t (Φ t 0 z) w‖ₑ) :=
      ((pr_linK_measurable hbase ht).comp hJ).eNorm
    calc ∫⁻ z', ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0)
        = ∫⁻ w, ‖linearisedKernel α f t (Φ t 0 z) w‖ₑ ∂(vlasovMeasure f t) := hmp.lintegral_comp hg
      _ ≤ ∫⁻ w, (ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position (Φ t 0 z) - position w)‖ +
            ENNReal.ofReal (B * M)) ∂(vlasovMeasure f t) :=
          lintegral_mono fun w => pr_enorm_linK_le (hB t ht) (fun x => hM t ht x) hB0 _ _
      _ ≤ _ := hbound (position (Φ t 0 z))
  · have hJ : Measurable (fun w : Phase => (w, Φ t 0 z')) := measurable_id.prodMk measurable_const
    have hg : Measurable (fun w : Phase => ‖linearisedKernel α f t w (Φ t 0 z')‖ₑ) :=
      ((pr_linK_measurable hbase ht).comp hJ).eNorm
    calc ∫⁻ z, ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0)
        = ∫⁻ w, ‖linearisedKernel α f t w (Φ t 0 z')‖ₑ ∂(vlasovMeasure f t) := hmp.lintegral_comp hg
      _ ≤ ∫⁻ w, (ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position (Φ t 0 z') - position w)‖ +
            ENNReal.ofReal (B * M)) ∂(vlasovMeasure f t) :=
          lintegral_mono fun w => by
            have h1 := pr_enorm_linK_le (hB t ht) (fun x => hM t ht x) hB0 w (Φ t 0 z')
            rw [pr_norm_riesz_sub_comm] at h1
            exact h1
      _ ≤ _ := hbound (position (Φ t 0 z'))

/-- Composition of a jointly measurable kernel with a measurable map (abstract `K`). -/
theorem pr_uncurry_comp_measurable {K : Phase → Phase → ℝ} (hK : Measurable (Function.uncurry K))
    {Ψ : Phase → Phase} (hΨ : Measurable Ψ) :
    Measurable (Function.uncurry fun z z' => K (Ψ z) (Ψ z')) :=
  hK.comp ((hΨ.comp measurable_fst).prodMk (hΨ.comp measurable_snd))

/-- **Pulled-back operator (frozen statement proved).** For `t ∈ [0,T+1]` the pulled-back kernel
defines a bounded integral operator on `L²(f_0 dz)` (TeX 370–388). -/
theorem exists_pulledBackOperator_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam := by
  have hex : ∀ t : ℝ, ∃ T' : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      t ∈ profileTimeInterval T → RepresentsIntegralOperator (pulledBackKernel α f Φ t) T' := by
    intro t
    by_cases ht : t ∈ profileTimeInterval T
    · obtain ⟨CR, hCR, hrow, hcol⟩ := pr_pulled_bounds hbase hα hframe ht
      have hΦ : Measurable (Φ t 0) := (hframe.pushes_measure t ht).measurable
      have hLm : Measurable (Function.uncurry (linearisedKernel α f t)) :=
        pr_linK_measurable hbase ht
      have hKm : Measurable (Function.uncurry (pulledBackKernel α f Φ t)) :=
        pr_uncurry_comp_measurable hLm hΦ
      obtain ⟨T', hT'⟩ := pr_schur_exists_operator (μ := vlasovMeasure f 0) hKm
        (Cr := CR.toNNReal) (Cc := CR.toNNReal)
        (Filter.Eventually.of_forall fun z => by rw [ENNReal.coe_toNNReal hCR.ne]; exact hrow z)
        (Filter.Eventually.of_forall fun z' => by rw [ENNReal.coe_toNNReal hCR.ne]; exact hcol z')
      exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Tfam hTfam using hex
  exact ⟨Tfam, fun t ht => hTfam t ht⟩

end RieszChaos.Proofs
