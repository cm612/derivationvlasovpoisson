module

public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.Proofs.KernelP2
public import RieszChaos.ProofsB.InterfaceAudit

/-!
# Uniform-in-`R` operator-norm bounds for the regularised generator (m1)

For a `SoftProfileCoulomb T0 f` and a `SoftVlasovFrameFields T0 f Φ`:

* `ecm1_regKernel_le_riesz`: `|K^R x| ≤ |K x|` pointwise;
* `ecm1_phase_row_bound_uniform`: a single finite `ENNReal` bound `CK` for the
  phase row integral `∫⁻ |K(x - x')| dμ_t` over all `t ∈ [0,T0]`;
* `ecm1_regField_bound`: the regularised field is bounded by a constant
  independent of `R > 0`, `t`, `x`;
* `ecm1_reg_schur_uniform` / `ecm1_regTR_uniform`: representing operators
  `T^R t` of the regularised pulled-back kernel with operator norm `≤ C`
  independent of `R > 0` and `t ∈ [0,T0]` (and norm-continuous in `t`);
* `ecm1_propagator_norm_uniform`: their Dyson propagators satisfy
  `‖U^R t s‖ ≤ exp (C * T0)` uniformly in `R`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## Pointwise domination by the exact kernel -/

lemma ecm1_regKernel_norm_neg {α : ℝ} {χ : ℝ → ℝ} {R : ℝ} (x : Pos) :
    ‖regularisedKernel α χ R (-x)‖ = ‖regularisedKernel α χ R x‖ := by
  by_cases hR : 0 < R
  · rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos hR, norm_smul, norm_smul,
      norm_neg, pr_norm_riesz_neg α x]
  · rw [regularisedKernel_of_nonpos hR, regularisedKernel_of_nonpos hR]

theorem ecm1_regKernel_le_riesz {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (R : ℝ) (x : Pos) :
    ‖regularisedKernel α χ R x‖ ≤ ‖rieszKernel α x‖ := by
  by_cases hR : 0 < R
  · rw [regularisedKernel_of_pos hR, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hχ.le_one (div_nonneg (norm_nonneg x) hR.le)))]
    have h1 : 1 - χ (‖x‖ / R) ≤ 1 := by
      linarith [hχ.nonneg (div_nonneg (norm_nonneg x) hR.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · rw [regularisedKernel_of_nonpos hR, norm_zero]
    exact norm_nonneg _

/-! ## Uniform-in-`t` phase row bound -/

theorem ecm1_phase_row_bound_uniform {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) :
    ∃ CK : ENNReal, CK < ⊤ ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ ∂(vlasovMeasure f t) ≤ CK := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC0, hC⟩ := ecm1_decay_value hf
  have hc0 : 0 ≤ C * 2 ^ 8 := mul_nonneg hC0 (by positivity)
  have hA0 : ∀ y : Pos, 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := fun y =>
    Real.rpow_nonneg (by positivity) _
  have hpt : ∀ t ∈ softTimeInterval T0, ∀ w : Phase, f t w ≤ C * 2 ^ 8 *
      ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro t ht w
    calc f t w ≤ ‖f t w‖ := Real.le_norm_self _
      _ ≤ C * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          (hC t ht w).trans (mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) hC0)
      _ = C * 2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ))) := by ring
  have hq := pr_weight_lintegral_lt_top (pr_q_integrable hα) (pr_q_nonneg 2)
  have hA := pr_weight_lintegral_lt_top pr_ipow4_integrable hA0
  refine ⟨ENNReal.ofReal (C * 2 ^ 8) * ((∫⁻ y, ENNReal.ofReal (pr_q 2 y) ∂(volume : Measure Pos)) +
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
      ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨hq, hA⟩)) hA, fun t ht x => ?_⟩
  have hs : Measurable (fun w : Phase => x - w.1) := measurable_const.sub measurable_fst
  have hmeasK : Measurable (fun w : Phase => ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖) :=
    ((pr_rieszKernel_measurable 2).comp hs).norm.ennreal_ofReal
  have hwd : ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ ∂(vlasovMeasure f t) =
      ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ ∂(volume : Measure Phase) :=
    lintegral_withDensity_eq_lintegral_mul _ (ecm1_density_measurable hf ht) hmeasK
  have hpw2 : ∀ w : Phase, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ * ENNReal.ofReal (f t w) ≤
      (ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ * ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) := by
    intro w
    have hK0 := norm_nonneg (rieszKernel 2 (x - w.1))
    have hA1 : 0 ≤ (1 + ‖w.1‖) ^ (-(4 : ℝ)) := hA0 w.1
    have hA2 : 0 ≤ (1 + ‖w.2‖) ^ (-(4 : ℝ)) := hA0 w.2
    have hkey : ‖rieszKernel 2 (x - w.1)‖ * f t w ≤
        (‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ)) := by
      calc ‖rieszKernel 2 (x - w.1)‖ * f t w ≤
            ‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 *
              ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hpt t ht w) hK0
        _ = _ := by ring
    have e1 : ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ * ENNReal.ofReal (f t w) =
        ENNReal.ofReal (‖rieszKernel 2 (x - w.1)‖ * f t w) := (ENNReal.ofReal_mul hK0).symm
    have e2 : ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ *
        ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ))) =
        ENNReal.ofReal (‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) :=
      (ENNReal.ofReal_mul hK0).symm
    have e3 : ENNReal.ofReal (‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
        ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) =
        ENNReal.ofReal ((‖rieszKernel 2 (x - w.1)‖ * (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          (1 + ‖w.2‖) ^ (-(4 : ℝ))) :=
      (ENNReal.ofReal_mul (mul_nonneg hK0 (mul_nonneg hc0 hA1))).symm
    rw [e1, e2, e3]
    exact ENNReal.ofReal_le_ofReal hkey
  have hKy : Measurable (fun y : Pos => ENNReal.ofReal ‖rieszKernel 2 (x - y)‖) :=
    ((pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_id)).norm.ennreal_ofReal
  have hAy : Measurable (fun y : Pos => ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.mul ((measurable_const.add measurable_norm).pow_const _))).ennreal_ofReal
  have hGv : Measurable (fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ)))) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  rw [hwd]
  calc ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ ∂(volume : Measure Phase)
      = ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ * ENNReal.ofReal (f t w) ∂(volume : Measure Phase) :=
        lintegral_congr fun w => mul_comm _ _
    _ ≤ ∫⁻ w, (ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖w.1‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ((1 + ‖w.2‖) ^ (-(4 : ℝ))) ∂(volume : Measure Phase) :=
        lintegral_mono hpw2
    _ = (∫⁻ y, ENNReal.ofReal ‖rieszKernel 2 (x - y)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)) *
          ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        lintegral_prod_mul (f := fun y : Pos => ENNReal.ofReal ‖rieszKernel 2 (x - y)‖ *
          ENNReal.ofReal (C * 2 ^ 8 * (1 + ‖y‖) ^ (-(4 : ℝ))))
          (g := fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) ^ (-(4 : ℝ))))
          (((hKy.mul hAy)).aemeasurable) (hGv.aemeasurable)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pr_row_yintegral hα hc0 x) zero_le

/-! ## Uniform bound on the regularised field -/

theorem ecm1_regField_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ R f t x‖ ≤ C := by
  obtain ⟨CK, hCKtop, hrow⟩ := ecm1_phase_row_bound_uniform hf
  refine ⟨CK.toReal, ENNReal.toReal_nonneg, fun R t ht x => ?_⟩
  -- measurability of the regularised kernel in the phase variable
  have hKm : Measurable (fun y : Pos => regularisedKernel 2 χ R (x - y)) := by
    by_cases hR : 0 < R
    · exact (pr_regKernel_measurable (α := 2) hχ hR).comp (measurable_const.sub measurable_id)
    · have hzero : (fun y : Pos => regularisedKernel 2 χ R (x - y)) = fun _ => 0 := by
        funext y; exact regularisedKernel_of_nonpos hR _
      rw [hzero]; exact measurable_const
  -- phase integral bound via the row bound and |K^R| ≤ |K|
  have hrint : ∫ w : Phase, ‖regularisedKernel 2 χ R (x - w.1)‖ ∂(vlasovMeasure f t) ≤ CK.toReal := by
    have hnn : 0 ≤ᵐ[vlasovMeasure f t] fun w : Phase =>
        ‖regularisedKernel 2 χ R (x - w.1)‖ :=
      Filter.Eventually.of_forall fun w => norm_nonneg _
    have hmeas : AEStronglyMeasurable (fun w : Phase =>
        ‖regularisedKernel 2 χ R (x - w.1)‖) (vlasovMeasure f t) :=
      ((hKm.comp measurable_fst).norm).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    have hl : ∫⁻ w : Phase, ENNReal.ofReal ‖regularisedKernel 2 χ R (x - w.1)‖ ∂(vlasovMeasure f t)
        ≤ CK := by
      refine le_trans (lintegral_mono fun w => ?_) (hrow t ht x)
      exact ENNReal.ofReal_le_ofReal (ecm1_regKernel_le_riesz hχ R (x - w.1))
    have hfin : ∫⁻ w : Phase, ENNReal.ofReal ‖regularisedKernel 2 χ R (x - w.1)‖ ∂(vlasovMeasure f t) < ⊤ :=
      lt_of_le_of_lt hl hCKtop
    exact ENNReal.toReal_mono hCKtop.ne hl
  -- Fubini identity: ∫ w, g(w.1) dμ_t = ∫ y, ρ_t(y) g(y) dy
  have hFub : ∫ w : Phase, ‖regularisedKernel 2 χ R (x - w.1)‖ ∂(vlasovMeasure f t)
      = ∫ y : Pos, spatialDensity f t y * ‖regularisedKernel 2 χ R (x - y)‖ := by
    have hKRbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Pos, ‖regularisedKernel 2 χ R z‖ ≤ B := by
      by_cases hR : 0 < R
      · exact ⟨R ^ (-2 : ℝ), Real.rpow_nonneg hR.le _, fun z => pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR z⟩
      · exact ⟨0, le_rfl, fun z => by rw [regularisedKernel_of_nonpos hR z, norm_zero]⟩
    obtain ⟨B, hB0, hB⟩ := hKRbdd
    have hint : Integrable (fun w : Phase => f t w • ‖regularisedKernel 2 χ R (x - w.1)‖)
        (volume : Measure Phase) := by
      refine Integrable.mono' ((hf.classical.integrable t ht).norm.const_mul B) ?_
        (Filter.Eventually.of_forall fun w => ?_)
      · exact ((hf.regularity.slice_contDiff t ht).continuous.measurable.aestronglyMeasurable.mul
          (((hKm.comp measurable_fst).norm).aestronglyMeasurable))
      · rw [norm_smul, norm_norm, Real.norm_eq_abs, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB (x - w.1)) (abs_nonneg (f t w))
    rw [ecm1_vlasov_integral (E := ℝ) hf ht (fun w : Phase => (‖regularisedKernel 2 χ R (x - w.1)‖ : ℝ))]
    rw [Measure.volume_eq_prod, integral_prod _ hint]
    congr 1
    funext y
    rw [spatialDensity, ← integral_mul_const]
    simp only [smul_eq_mul]
  -- norm of the field bounded by the phase integral
  calc ‖regularisedRieszField 2 χ R f t x‖
      = ‖∫ y : Pos, spatialDensity f t y • regularisedKernel 2 χ R (x - y)‖ := rfl
    _ ≤ ∫ y : Pos, ‖spatialDensity f t y • regularisedKernel 2 χ R (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y : Pos, spatialDensity f t y * ‖regularisedKernel 2 χ R (x - y)‖ := by
        apply integral_congr_ae
        filter_upwards with y
        rw [norm_smul, Real.norm_of_nonneg (ecm1_spatialDensity_nonneg hf ht y)]
    _ = ∫ w : Phase, ‖regularisedKernel 2 χ R (x - w.1)‖ ∂(vlasovMeasure f t) := hFub.symm
    _ ≤ CK.toReal := hrint


/-! ## Uniform pulled-back Schur bounds and representing operators -/

/-- The Schur operator represents its kernel. -/
lemma ecm1_pr_schurOp_represents {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {K : X → X → ℝ} (hKm : Measurable (Function.uncurry K))
    {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc) :
    RepresentsIntegralOperator K (pr_schurOp (μ := μ) hKm hrow hcol) := by
  intro f
  have hc : (pr_schurOp (μ := μ) hKm hrow hcol f : X → ℝ) =ᵐ[μ] pr_schurFun K f :=
    MemLp.coeFn_toLp (pr_schurFun_memLp hKm hrow hcol f)
  filter_upwards [hc] with x hx
  exact hx

lemma ecm1_pr_schurOp_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {K : X → X → ℝ} (hKm : Measurable (Function.uncurry K))
    {Cr Cc : NNReal}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ Cc) :
    ‖pr_schurOp (μ := μ) hKm hrow hcol‖ ≤ Real.sqrt ((Cr : ℝ) * (Cc : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity)
    (fun f => pr_schurLinear_bound hKm hrow hcol f)

/-- Pointwise `ℝ≥0∞` bound of the regularised linearised kernel. -/
lemma ecm1_regLin_enorm_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B CE : ℝ} (hB0 : 0 ≤ B) (hCE0 : 0 ≤ CE)
    (hB : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hCE : ∀ R : ℝ, ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ R f t x‖ ≤ CE)
    {R : ℝ} {t : ℝ} (ht : t ∈ softTimeInterval T0) (w w' : Phase) :
    ‖regularisedLinearisedKernel 2 χ R f t w w'‖ₑ ≤
      ENNReal.ofReal B * ENNReal.ofReal ‖regularisedKernel 2 χ R (w.1 - w'.1)‖ +
        ENNReal.ofReal (B * CE) := by
  have h1 : ‖regularisedLinearisedKernel 2 χ R f t w w'‖ ≤
      B * (‖regularisedKernel 2 χ R (w.1 - w'.1)‖ + CE) := by
    unfold regularisedLinearisedKernel regularisedForceKernel
    refine (norm_inner_le_norm _ _).trans ?_
    have hEb : ‖regularisedRieszField 2 χ R f t w.1‖ ≤ CE := hCE R t ht w.1
    have hBψ : ‖velocityScore f t w‖ ≤ B := hB t ht w
    refine mul_le_mul hBψ ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hB0
    exact add_le_add le_rfl hEb
  calc ‖regularisedLinearisedKernel 2 χ R f t w w'‖ₑ
      = ENNReal.ofReal ‖regularisedLinearisedKernel 2 χ R f t w w'‖ := by
          rw [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal (B * (‖regularisedKernel 2 χ R (w.1 - w'.1)‖ + CE)) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal B * ENNReal.ofReal ‖regularisedKernel 2 χ R (w.1 - w'.1)‖ +
          ENNReal.ofReal (B * CE) := by
        rw [mul_add, ENNReal.ofReal_add (mul_nonneg hB0 (norm_nonneg _))
          (mul_nonneg hB0 hCE0), ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul hB0]

lemma ecm1_regLin_measurable_fst {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} {t : ℝ} (ht : t ∈ softTimeInterval T0) (a : Phase) :
    Measurable (fun w : Phase => regularisedLinearisedKernel 2 χ R f t a w) := by
  have hKm : Measurable (fun w : Phase => regularisedKernel 2 χ R (a.1 - w.1)) := by
    by_cases hR : 0 < R
    · exact (pr_regKernel_measurable (α := 2) hχ hR).comp
        (measurable_const.sub measurable_fst)
    · have hz : (fun w : Phase => regularisedKernel 2 χ R (a.1 - w.1)) = fun _ => 0 :=
        funext fun w => regularisedKernel_of_nonpos hR _
      rw [hz]; exact measurable_const
  have hEm : Measurable (fun w : Phase => regularisedRieszField 2 χ R f t a.1) :=
    measurable_const
  unfold regularisedLinearisedKernel regularisedForceKernel
  exact Measurable.inner measurable_const (hKm.sub hEm)

lemma ecm1_regLin_measurable_snd {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} {t : ℝ} (ht : t ∈ softTimeInterval T0) (a : Phase) :
    Measurable (fun w : Phase => regularisedLinearisedKernel 2 χ R f t w a) := by
  have hscore : Measurable (fun w : Phase => velocityScore f t w) :=
    (ecm1_score_continuous hf hT0 ht).measurable
  have hKm : Measurable (fun w : Phase => regularisedKernel 2 χ R (w.1 - a.1)) := by
    by_cases hR : 0 < R
    · exact (pr_regKernel_measurable (α := 2) hχ hR).comp
        ((measurable_fst : Measurable (fun w : Phase => w.1)).sub measurable_const)
    · have hz : (fun w : Phase => regularisedKernel 2 χ R (w.1 - a.1)) = fun _ => 0 :=
        funext fun w => regularisedKernel_of_nonpos hR _
      rw [hz]; exact measurable_const
  have hEm : Measurable (fun w : Phase => regularisedRieszField 2 χ R f t w.1) := by
    by_cases hR : 0 < R
    · have hm := (ecm1_kernel_field_measurable hf ht
        (pr_regKernel_measurable (α := 2) hχ hR)).comp (measurable_fst : Measurable (fun w : Phase => w.1))
      exact hm
    · have hz : (fun w : Phase => regularisedRieszField 2 χ R f t w.1) = fun _ => 0 := by
        funext w
        have hz2 : (fun y : Pos => spatialDensity f t y • regularisedKernel 2 χ R (w.1 - y)) =
            fun _ => 0 := funext fun y => by rw [regularisedKernel_of_nonpos hR, smul_zero]
        unfold regularisedRieszField
        rw [hz2]; simp
      rw [hz]; exact measurable_const
  unfold regularisedLinearisedKernel regularisedForceKernel
  exact Measurable.inner hscore (hKm.sub hEm)

set_option maxHeartbeats 790000 in
lemma ecm1_reg_pulled_row_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} {t : ℝ}
    (ht : t ∈ softTimeInterval T0) (z : Phase)
    {B CE : ℝ} (hB0 : 0 ≤ B) (hCE0 : 0 ≤ CE)
    (hB : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hCE : ∀ R : ℝ, ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ R f t x‖ ≤ CE)
    {CK : ENNReal}
    (hK : ∀ x : Pos, ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖
      ∂(vlasovMeasure f t) ≤ CK) :
    ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ
        ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal B * CK + ENNReal.ofReal (B * CE) := by
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  haveI : IsProbabilityMeasure (vlasovMeasure f t) :=
    ecm1_isProbabilityMeasure_vlasovMeasure hΦ hprob0 ht
  have hmp := hΦ.pushes_measure t ht
  have hg : Measurable (fun w : Phase =>
      ‖regularisedLinearisedKernel 2 χ R f t (Φ t 0 z) w‖ₑ) :=
    (ecm1_regLin_measurable_fst hf hχ ht (Φ t 0 z)).eNorm
  have hstep := hmp.lintegral_comp hg
  change ∫⁻ z', ‖regularisedLinearisedKernel 2 χ R f t (Φ t 0 z) (Φ t 0 z')‖ₑ
      ∂(vlasovMeasure f 0) ≤ _
  rw [hstep]
  have hpt : ∀ w : Phase, ‖regularisedLinearisedKernel 2 χ R f t (Φ t 0 z) w‖ₑ ≤
      ENNReal.ofReal B * ENNReal.ofReal ‖regularisedKernel 2 χ R ((Φ t 0 z).1 - w.1)‖ +
        ENNReal.ofReal (B * CE) :=
    fun w => ecm1_regLin_enorm_le (R := R) hf hχ hB0 hCE0 hB hCE ht (Φ t 0 z) w
  refine le_trans (lintegral_mono hpt) ?_
  set g : Phase → ENNReal := fun w =>
    ENNReal.ofReal ‖regularisedKernel 2 χ R ((Φ t 0 z).1 - w.1)‖ with hgdef
  have hsplit : ∫⁻ w : Phase, (ENNReal.ofReal B * g w + ENNReal.ofReal (B * CE))
        ∂(vlasovMeasure f t) =
      ENNReal.ofReal B * ∫⁻ w : Phase, g w ∂(vlasovMeasure f t) +
        ENNReal.ofReal (B * CE) := by
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
  rw [hsplit]
  have hbase : ∫⁻ w : Phase, g w ∂(vlasovMeasure f t) ≤ CK := by
    refine le_trans (lintegral_mono fun w => ?_) (hK ((Φ t 0 z).1))
    exact ENNReal.ofReal_le_ofReal (ecm1_regKernel_le_riesz hχ R _)
  have hmul : ENNReal.ofReal B * (∫⁻ w : Phase, g w ∂(vlasovMeasure f t)) ≤
      ENNReal.ofReal B * CK := by gcongr
  simpa [add_comm] using add_le_add_left hmul (ENNReal.ofReal (B * CE))

set_option maxHeartbeats 790000 in
lemma ecm1_reg_pulled_col_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} {t : ℝ}
    (ht : t ∈ softTimeInterval T0) (z' : Phase)
    {B CE : ℝ} (hB0 : 0 ≤ B) (hCE0 : 0 ≤ CE)
    (hB : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hCE : ∀ R : ℝ, ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ R f t x‖ ≤ CE)
    {CK : ENNReal}
    (hK : ∀ x : Pos, ∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (x - w.1)‖
      ∂(vlasovMeasure f t) ≤ CK) :
    ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ
        ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal B * CK + ENNReal.ofReal (B * CE) := by
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  haveI : IsProbabilityMeasure (vlasovMeasure f t) :=
    ecm1_isProbabilityMeasure_vlasovMeasure hΦ hprob0 ht
  have hmp := hΦ.pushes_measure t ht
  have hg : Measurable (fun w : Phase =>
      ‖regularisedLinearisedKernel 2 χ R f t w (Φ t 0 z')‖ₑ) :=
    (ecm1_regLin_measurable_snd hf hT0 hχ ht (Φ t 0 z')).eNorm
  have hstep := hmp.lintegral_comp hg
  change ∫⁻ z, ‖regularisedLinearisedKernel 2 χ R f t (Φ t 0 z) (Φ t 0 z')‖ₑ
      ∂(vlasovMeasure f 0) ≤ _
  rw [hstep]
  have hpt : ∀ w : Phase, ‖regularisedLinearisedKernel 2 χ R f t w (Φ t 0 z')‖ₑ ≤
      ENNReal.ofReal B * ENNReal.ofReal ‖regularisedKernel 2 χ R (w.1 - (Φ t 0 z').1)‖ +
        ENNReal.ofReal (B * CE) :=
    fun w => ecm1_regLin_enorm_le (R := R) hf hχ hB0 hCE0 hB hCE ht w (Φ t 0 z')
  refine le_trans (lintegral_mono hpt) ?_
  set g : Phase → ENNReal := fun w =>
    ENNReal.ofReal ‖regularisedKernel 2 χ R (w.1 - (Φ t 0 z').1)‖ with hgdef
  have hsplit : ∫⁻ w : Phase, (ENNReal.ofReal B * g w + ENNReal.ofReal (B * CE))
        ∂(vlasovMeasure f t) =
      ENNReal.ofReal B * ∫⁻ w : Phase, g w ∂(vlasovMeasure f t) +
        ENNReal.ofReal (B * CE) := by
    rw [lintegral_add_right _ measurable_const,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, measure_univ, mul_one]
  rw [hsplit]
  have hbase : ∫⁻ w : Phase, g w ∂(vlasovMeasure f t) ≤ CK := by
    have hcomm : ∀ w : Phase, g w =
        ENNReal.ofReal ‖regularisedKernel 2 χ R ((Φ t 0 z').1 - w.1)‖ := by
      intro w
      simp only [hgdef]
      congr 1
      rw [← ecm1_regKernel_norm_neg (χ := χ) (R := R) (w.1 - (Φ t 0 z').1)]
      congr 1
      abel
    calc ∫⁻ w : Phase, g w ∂(vlasovMeasure f t)
        = ∫⁻ w : Phase, ENNReal.ofReal
            ‖regularisedKernel 2 χ R ((Φ t 0 z').1 - w.1)‖ ∂(vlasovMeasure f t) :=
          lintegral_congr hcomm
      _ ≤ CK := by
          refine le_trans (lintegral_mono fun w => ?_) (hK ((Φ t 0 z').1))
          exact ENNReal.ofReal_le_ofReal (ecm1_regKernel_le_riesz hχ R _)
  have hmul : ENNReal.ofReal B * (∫⁻ w : Phase, g w ∂(vlasovMeasure f t)) ≤
      ENNReal.ofReal B * CK := by gcongr
  simpa [add_comm] using add_le_add_left hmul (ENNReal.ofReal (B * CE))

theorem ecm1_reg_pulled_bounds_uniform {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ CR : ENNReal, CR < ⊤ ∧
      (∀ R : ℝ, ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
        ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ
          ∂(vlasovMeasure f 0) ≤ CR) ∧
      (∀ R : ℝ, ∀ t ∈ softTimeInterval T0, ∀ z' : Phase,
        ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ
          ∂(vlasovMeasure f 0) ≤ CR) := by
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound hf hT0 hχ
  obtain ⟨CK, hCKtop, hK⟩ := ecm1_phase_row_bound_uniform hf
  refine ⟨ENNReal.ofReal B * CK + ENNReal.ofReal (B * CE),
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCKtop,
      ENNReal.ofReal_lt_top⟩, ?_, ?_⟩
  · intro R t ht z
    exact ecm1_reg_pulled_row_le hf hΦ hT0 hχ ht z hB0 hCE0 hB hCE (hK t ht)
  · intro R t ht z'
    exact ecm1_reg_pulled_col_le hf hΦ hT0 hχ ht z' hB0 hCE0 hB hCE (hK t ht)

/-- Uniform Schur representatives of the regularised pulled-back kernels. -/
theorem ecm1_reg_schur_uniform {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
      ∃ T : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
        RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) T ∧
          ‖T‖ ≤ C := by
  haveI := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨CR, hCRtop, hrowR, hcolR⟩ :=
    ecm1_reg_pulled_bounds_uniform hf hΦ hT0 hχ
  refine ⟨CR.toReal, ENNReal.toReal_nonneg, fun R hR t ht => ?_⟩
  have hKm := ecm1_reg_pulled_measurable hf hΦ hT0 hχ hR ht
  have hrow : ∀ᵐ z ∂(vlasovMeasure f 0),
      ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ
        ∂(vlasovMeasure f 0) ≤ CR.toNNReal := by
    filter_upwards with z
    rw [ENNReal.coe_toNNReal hCRtop.ne]
    exact hrowR R t ht z
  have hcol : ∀ᵐ z' ∂(vlasovMeasure f 0),
      ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ
        ∂(vlasovMeasure f 0) ≤ CR.toNNReal := by
    filter_upwards with z'
    rw [ENNReal.coe_toNNReal hCRtop.ne]
    exact hcolR R t ht z'
  let T := pr_schurOp (μ := vlasovMeasure f 0) hKm (Cr := CR.toNNReal) (Cc := CR.toNNReal)
    hrow hcol
  refine ⟨T, ecm1_pr_schurOp_represents hKm hrow hcol, ?_⟩
  have hnorm := ecm1_pr_schurOp_norm_le (μ := vlasovMeasure f 0) hKm (Cr := CR.toNNReal)
    (Cc := CR.toNNReal) hrow hcol
  have hsq : Real.sqrt (((CR.toNNReal : ℝ)) * ((CR.toNNReal : ℝ))) = (CR.toNNReal : ℝ) := by
    rw [← sq, Real.sqrt_sq (by positivity)]
  exact hnorm.trans_eq hsq

/-- A single family of representing operators for all `R > 0`, norm-continuous in
time and with operator norm uniformly bounded in `R` and `t`. -/
theorem ecm1_regTR_uniform {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ TR : ℝ → ℝ →
        (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
        (∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
          RepresentsIntegralOperator
            (regularisedPulledBackKernel 2 χ R f Φ t) (TR R t)) ∧
        (∀ R : ℝ, 0 < R → ContinuousOn (TR R) (softTimeInterval T0)) ∧
        (∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0, ‖TR R t‖ ≤ C) := by
  classical
  haveI := ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨C, hC0, hschur⟩ := ecm1_reg_schur_uniform hf hΦ hT0 hχ
  -- choose the Schur operator for each (R, t)
  let TR : ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun R t => if hR : 0 < R then
      if ht : t ∈ softTimeInterval T0 then
        Classical.choose (hschur R hR t ht)
      else 0
    else 0
  have hrep : ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ R f Φ t) (TR R t) := by
    intro R hR t ht
    simp only [TR, dif_pos hR, dif_pos ht]
    exact (Classical.choose_spec (hschur R hR t ht)).1
  have hnorm : ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0, ‖TR R t‖ ≤ C := by
    intro R hR t ht
    simp only [TR, dif_pos hR, dif_pos ht]
    exact (Classical.choose_spec (hschur R hR t ht)).2
  have hcont : ∀ R : ℝ, 0 < R → ContinuousOn (TR R) (softTimeInterval T0) := by
    intro R hR
    obtain ⟨M, hM0, hM⟩ := ecm1_regPulled_bound hf hΦ hT0 hχ hR
    exact rb_norm_continuousOn_of_kernel hM0 (hrep R hR)
      (fun t ht => ecm1_reg_pulled_measurable hf hΦ hT0 hχ hR ht)
      (fun t ht x y => hM t ht x y)
      (fun x y => ecm1_regPulled_continuousOn_time hf hΦ hT0 hχ hR x y)
  exact ⟨C, hC0, TR, hrep, hcont, hnorm⟩

/-- Uniform-in-`R` Dyson propagator bound: `‖U^R t s‖ ≤ exp (C * T0)`. -/
theorem ecm1_propagator_norm_uniform {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ (TR : ℝ → ℝ →
          (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
        (Ud : ℝ → ℝ → ℝ →
          (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))),
        (∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
          RepresentsIntegralOperator
            (regularisedPulledBackKernel 2 χ R f Φ t) (TR R t)) ∧
        (∀ R : ℝ, 0 < R → IsLinearisedPropagator (softTimeInterval T0)
          (regularisedPulledBackKernel 2 χ R f Φ) (TR R) (Ud R)) ∧
        (∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
          ∀ s ∈ softTimeInterval T0, ‖Ud R t s‖ ≤ Real.exp (C * T0)) := by
  obtain ⟨C, hC0, TR, hrep, hcont, hnorm⟩ := ecm1_regTR_uniform hf hΦ hT0 hχ
  let Ud : ℝ → ℝ → ℝ →
      (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun R t s => pr_U (kpExt (TR R) 0 T0) t s
  have hprop : ∀ R : ℝ, 0 < R → IsLinearisedPropagator (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ R f Φ) (TR R) (Ud R) := by
    intro R hR
    exact kp_isProp (hrep R hR) (hcont R hR) hT0.le
  have hbound : ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
      ∀ s ∈ softTimeInterval T0, ‖Ud R t s‖ ≤ Real.exp (C * T0) := by
    intro R hR t ht s hs
    have hTc : Continuous (kpExt (TR R) 0 T0) :=
      (hcont R hR).comp_continuous (kpProj_continuous 0 T0)
        (fun x => kpProj_mem hT0.le x)
    have hM : ∀ r : ℝ, ‖kpExt (TR R) 0 T0 r‖ ≤ C := fun r => by
      simpa [kpExt, kpProj_of_mem (kpProj_mem hT0.le r)] using
        hnorm R hR (kpProj 0 T0 r) (kpProj_mem hT0.le r)
    have h := pr_U_norm_le (T := kpExt (TR R) 0 T0) hTc hM s t
    have h1 : ‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
    have hle : |t - s| ≤ T0 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    calc ‖Ud R t s‖ = ‖pr_U (kpExt (TR R) 0 T0) t s‖ := rfl
      _ ≤ ‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))‖ *
            Real.exp (C * |t - s|) := h
      _ ≤ 1 * Real.exp (C * |t - s|) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp (C * |t - s|) := one_mul _
      _ ≤ Real.exp (C * T0) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hC0)
  exact ⟨C, hC0, TR, Ud, hrep, hprop, hbound⟩

end RieszChaos.ProofsB
