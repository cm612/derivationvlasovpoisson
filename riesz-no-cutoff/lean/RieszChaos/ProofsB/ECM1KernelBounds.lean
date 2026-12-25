module
public import RieszChaos.ProofsB.ECM1OperatorsWeak
public import RieszChaos.ProofsB.ECM1UniformOpNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Pointwise bound on the regularised pulled-back kernel:
`|K^R_t(z,z')| ≤ C R^{-2}` uniformly in `R ∈ (0,1]`, `t ∈ [0,T0]` and `z,z'`. -/
lemma m4_Kx_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        |regularisedPulledBackKernel 2 χ R f Φ t z z'| ≤ C₁ / R ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound hf hT0 hχ
  refine ⟨B + B * CE, by positivity, fun R hR hR1 t ht z z' => ?_⟩
  have hψ : ‖velocityScore f t (Φ t 0 z)‖ ≤ B := hB t ht _
  have hKb : ‖regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))‖ ≤ R ^ (-2 : ℝ) :=
    pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR _
  have hEb : ‖regularisedRieszField 2 χ R f t (position (Φ t 0 z))‖ ≤ CE := hCE R t ht _
  have hsub : regularisedPulledBackKernel 2 χ R f Φ t z z' =
      ⟪velocityScore f t (Φ t 0 z),
        regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z')) -
          regularisedRieszField 2 χ R f t (position (Φ t 0 z))⟫_ℝ := rfl
  rw [hsub]
  have h1 : |⟪velocityScore f t (Φ t 0 z),
        regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z')) -
          regularisedRieszField 2 χ R f t (position (Φ t 0 z))⟫_ℝ| ≤
      ‖velocityScore f t (Φ t 0 z)‖ *
        (‖regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))‖ +
          ‖regularisedRieszField 2 χ R f t (position (Φ t 0 z))‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  have hrpow : R ^ (-2 : ℝ) = 1 / R ^ 2 := by
    rw [Real.rpow_neg hR.le]
    norm_num
  have hKb' : ‖regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))‖ ≤ 1 / R ^ 2 :=
    hKb.trans_eq hrpow
  have h2 : ‖velocityScore f t (Φ t 0 z)‖ *
        (‖regularisedKernel 2 χ R (position (Φ t 0 z) - position (Φ t 0 z'))‖ +
          ‖regularisedRieszField 2 χ R f t (position (Φ t 0 z))‖) ≤
      B * (1 / R ^ 2 + CE) := by
    refine mul_le_mul hψ ?_ (by positivity) hB0
    linarith
  have h3 : B * (1 / R ^ 2 + CE) ≤ (B + B * CE) / R ^ 2 := by
    have hR2le : R ^ 2 ≤ 1 := by nlinarith
    have hCEle : CE ≤ CE / R ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hCE0, hR2le]
    calc B * (1 / R ^ 2 + CE) = B / R ^ 2 + B * CE := by ring
      _ ≤ B / R ^ 2 + B * CE / R ^ 2 := by
          have h4 := mul_le_mul_of_nonneg_left hCEle hB0
          have h5 : B * (CE / R ^ 2) = B * CE / R ^ 2 := by ring
          linarith
      _ = (B + B * CE) / R ^ 2 := by ring
  exact h1.trans (h2.trans h3)

/-- Uniform row and column `L¹` bounds for the regularised pulled-back kernel,
uniform in `R > 0` and `t ∈ [0,T0]`. -/
lemma m4_Kx_rowcol {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
      (∀ z : Phase,
        ∫⁻ z', ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal CR) ∧
      (∀ z' : Phase,
        ∫⁻ z, ‖regularisedPulledBackKernel 2 χ R f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal CR) := by
  obtain ⟨CRnn, hCRtop, hrow, hcol⟩ :=
    ecm1_reg_pulled_bounds_uniform hf hΦ hT0 hχ
  refine ⟨CRnn.toReal, ENNReal.toReal_nonneg, fun R hR t ht => ⟨fun z => ?_, fun z' => ?_⟩⟩
  · rw [ENNReal.ofReal_toReal hCRtop.ne]
    exact hrow R t ht z
  · rw [ENNReal.ofReal_toReal hCRtop.ne]
    exact hcol R t ht z'

section General

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- `L²` norm of the section `kpSec` from the pointwise sup bound and the row `L¹` bound. -/
lemma m4_kpSec_norm_le (hK : WKernel μ Kx) {C₁ CR R : ℝ} (hC10 : 0 ≤ C₁) (hCR0 : 0 ≤ CR)
    (hR : 0 < R)
    (hsup : ∀ r z z', |Kx r z z'| ≤ C₁ / R ^ 2)
    (hrow : ∀ r z, ∫⁻ z', ‖Kx r z z'‖ₑ ∂μ ≤ ENNReal.ofReal CR)
    (r : ℝ) (z : Phase) :
    ‖kpSec hK r z‖ ≤ Real.sqrt (C₁ * CR) / R := by
  have hC10' : (0 : ℝ) ≤ C₁ / R ^ 2 := by positivity
  -- integrability of `|Kx r z ·|`
  have hint_abs : Integrable (fun w : Phase => |Kx r z w|) μ := by
    refine Integrable.of_bound ?_ (C₁ / R ^ 2) (ae_of_all _ fun w => ?_)
    · exact (kp_cont_slice hK r z).abs.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact hsup r z w
  have hint_sq : Integrable (fun w : Phase => (Kx r z w) ^ 2) μ := by
    refine Integrable.of_bound ?_ ((C₁ / R ^ 2) ^ 2) (ae_of_all _ fun w => ?_)
    · exact ((kp_cont_slice hK r z).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsup r z w) 2
  have hrowint : ∫ w : Phase, |Kx r z w| ∂μ ≤ CR := by
    have hmeas : AEStronglyMeasurable (fun w : Phase => |Kx r z w|) μ :=
      (kp_cont_slice hK r z).abs.aestronglyMeasurable
    have hnn : 0 ≤ᵐ[μ] fun w : Phase => |Kx r z w| := ae_of_all _ fun w => abs_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    have h1 : ∫⁻ w : Phase, ENNReal.ofReal |Kx r z w| ∂μ ≤ ENNReal.ofReal CR := by
      refine le_trans (lintegral_mono fun w => ?_) (hrow r z)
      rw [← Real.eNorm_eq_ofReal_abs]
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal hCR0] at h2
  have hsq : ‖kpSec hK r z‖ ^ 2 = ∫ w : Phase, (Kx r z w) ^ 2 ∂μ := by
    rw [kp_norm_sq_eq]
    have hcongr : (fun w : Phase => (kpSec hK r z : Phase → ℝ) w ^ 2) =ᵐ[μ]
        fun w : Phase => (Kx r z w) ^ 2 :=
      (kpSec_ae hK r z).mono fun w hw => by simp only [hw]
    exact integral_congr_ae hcongr
  have hmono : ∫ w : Phase, (Kx r z w) ^ 2 ∂μ ≤
      ∫ w : Phase, (C₁ / R ^ 2) * |Kx r z w| ∂μ := by
    refine integral_mono_ae hint_sq (hint_abs.const_mul _) (ae_of_all _ fun w => ?_)
    have h1 : |Kx r z w| ≤ C₁ / R ^ 2 := hsup r z w
    have h2 : (Kx r z w) ^ 2 = |Kx r z w| ^ 2 := (sq_abs _).symm
    show (Kx r z w) ^ 2 ≤ (C₁ / R ^ 2) * |Kx r z w|
    rw [h2]
    calc |Kx r z w| ^ 2 = |Kx r z w| * |Kx r z w| := sq _
      _ ≤ (C₁ / R ^ 2) * |Kx r z w| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hval : ∫ w : Phase, (C₁ / R ^ 2) * |Kx r z w| ∂μ ≤ (C₁ / R ^ 2) * CR := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hrowint hC10'
  have hsqle : ‖kpSec hK r z‖ ^ 2 ≤ (C₁ / R ^ 2) * CR := by
    calc ‖kpSec hK r z‖ ^ 2 = ∫ w : Phase, (Kx r z w) ^ 2 ∂μ := hsq
      _ ≤ ∫ w : Phase, (C₁ / R ^ 2) * |Kx r z w| ∂μ := hmono
      _ ≤ (C₁ / R ^ 2) * CR := hval
  have hnn : 0 ≤ (C₁ / R ^ 2) * CR := by positivity
  have hdiv : (C₁ / R ^ 2) * CR = C₁ * CR / R ^ 2 := by ring
  calc ‖kpSec hK r z‖ = Real.sqrt (‖kpSec hK r z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((C₁ / R ^ 2) * CR) := Real.sqrt_le_sqrt hsqle
    _ = Real.sqrt (C₁ * CR) / R := by
        rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq hR.le]

/-- `L²` norm of the left section `kpSecL` from the pointwise sup bound and the column `L¹` bound. -/
lemma m4_kpSecL_norm_le (hK : WKernel μ Kx) {C₁ CR R : ℝ} (hC10 : 0 ≤ C₁) (hCR0 : 0 ≤ CR)
    (hR : 0 < R)
    (hsup : ∀ r z z', |Kx r z z'| ≤ C₁ / R ^ 2)
    (hcol : ∀ r z', ∫⁻ z, ‖Kx r z z'‖ₑ ∂μ ≤ ENNReal.ofReal CR)
    (r : ℝ) (z : Phase) :
    ‖kpSecL hK r z‖ ≤ Real.sqrt (C₁ * CR) / R := by
  have hC10' : (0 : ℝ) ≤ C₁ / R ^ 2 := by positivity
  have hint_abs : Integrable (fun w : Phase => |Kx r w z|) μ := by
    refine Integrable.of_bound ?_ (C₁ / R ^ 2) (ae_of_all _ fun w => ?_)
    · exact (kp_cont_sliceL hK r z).abs.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact hsup r w z
  have hint_sq : Integrable (fun w : Phase => (Kx r w z) ^ 2) μ := by
    refine Integrable.of_bound ?_ ((C₁ / R ^ 2) ^ 2) (ae_of_all _ fun w => ?_)
    · exact ((kp_cont_sliceL hK r z).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsup r w z) 2
  have hcolint : ∫ w : Phase, |Kx r w z| ∂μ ≤ CR := by
    have hmeas : AEStronglyMeasurable (fun w : Phase => |Kx r w z|) μ :=
      (kp_cont_sliceL hK r z).abs.aestronglyMeasurable
    have hnn : 0 ≤ᵐ[μ] fun w : Phase => |Kx r w z| := ae_of_all _ fun w => abs_nonneg _
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    have h1 : ∫⁻ w : Phase, ENNReal.ofReal |Kx r w z| ∂μ ≤ ENNReal.ofReal CR := by
      refine le_trans (lintegral_mono fun w => ?_) (hcol r z)
      rw [← Real.eNorm_eq_ofReal_abs]
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal hCR0] at h2
  have hsq : ‖kpSecL hK r z‖ ^ 2 = ∫ w : Phase, (Kx r w z) ^ 2 ∂μ := by
    rw [kp_norm_sq_eq]
    have hcongr : (fun w : Phase => (kpSecL hK r z : Phase → ℝ) w ^ 2) =ᵐ[μ]
        fun w : Phase => (Kx r w z) ^ 2 :=
      (kpSecL_ae hK r z).mono fun w hw => by simp only [hw]
    exact integral_congr_ae hcongr
  have hmono : ∫ w : Phase, (Kx r w z) ^ 2 ∂μ ≤
      ∫ w : Phase, (C₁ / R ^ 2) * |Kx r w z| ∂μ := by
    refine integral_mono_ae hint_sq (hint_abs.const_mul _) (ae_of_all _ fun w => ?_)
    have h1 : |Kx r w z| ≤ C₁ / R ^ 2 := hsup r w z
    have h2 : (Kx r w z) ^ 2 = |Kx r w z| ^ 2 := (sq_abs _).symm
    show (Kx r w z) ^ 2 ≤ (C₁ / R ^ 2) * |Kx r w z|
    rw [h2]
    calc |Kx r w z| ^ 2 = |Kx r w z| * |Kx r w z| := sq _
      _ ≤ (C₁ / R ^ 2) * |Kx r w z| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hval : ∫ w : Phase, (C₁ / R ^ 2) * |Kx r w z| ∂μ ≤ (C₁ / R ^ 2) * CR := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcolint hC10'
  have hsqle : ‖kpSecL hK r z‖ ^ 2 ≤ (C₁ / R ^ 2) * CR := by
    calc ‖kpSecL hK r z‖ ^ 2 = ∫ w : Phase, (Kx r w z) ^ 2 ∂μ := hsq
      _ ≤ ∫ w : Phase, (C₁ / R ^ 2) * |Kx r w z| ∂μ := hmono
      _ ≤ (C₁ / R ^ 2) * CR := hval
  have hdiv : (C₁ / R ^ 2) * CR = C₁ * CR / R ^ 2 := by ring
  calc ‖kpSecL hK r z‖ = Real.sqrt (‖kpSecL hK r z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((C₁ / R ^ 2) * CR) := Real.sqrt_le_sqrt hsqle
    _ = Real.sqrt (C₁ * CR) / R := by
        rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq hR.le]

/-- Pointwise bound on the second-order kernel `kpB` from the `L²` section bounds. -/
lemma m4_kpB_bound (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M T0 R C₁ CR : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (hT0 : 0 ≤ T0)
    (hC10 : 0 ≤ C₁) (hCR0 : 0 ≤ CR) (hR : 0 < R)
    (hsup : ∀ r z z', |Kx r z z'| ≤ C₁ / R ^ 2)
    (hrow : ∀ r z, ∫⁻ z', ‖Kx r z z'‖ₑ ∂μ ≤ ENNReal.ofReal CR)
    (hcol : ∀ r z', ∫⁻ z, ‖Kx r z z'‖ₑ ∂μ ≤ ENNReal.ofReal CR)
    {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂ : C₁ * CR * (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) ≤ C₂) :
    ∀ r ∈ Set.Icc (0 : ℝ) T0, ∀ r' ∈ Set.Icc (0 : ℝ) T0,
      ∀ z z' : Phase, |kpB hK Tx r r' z z'| ≤ C₂ / R ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hn1 : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ := norm_nonneg _
  intro r hr r' hr' z z'
  unfold kpB
  have h1 := abs_real_inner_le_norm (kpSec hK r z) (pr_U Tx r r' (kpSecL hK r' z'))
  have h2 : ‖kpSec hK r z‖ ≤ Real.sqrt (C₁ * CR) / R :=
    m4_kpSec_norm_le hK hC10 hCR0 hR hsup hrow r z
  have h3 : ‖pr_U Tx r r' (kpSecL hK r' z')‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
        (Real.sqrt (C₁ * CR) / R) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hU := RieszChaos.ProofsB.pr_U_norm_le hTc hM r' r
    have hS : ‖kpSecL hK r' z'‖ ≤ Real.sqrt (C₁ * CR) / R :=
      m4_kpSecL_norm_le hK hC10 hCR0 hR hsup hcol r' z'
    have hd : |r - r'| ≤ T0 := by
      rw [abs_le]
      constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
    have hexp : Real.exp (M * |r - r'|) ≤ Real.exp (M * T0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd hM0)
    refine mul_le_mul (hU.trans ?_) hS (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left hexp hn1
  have hsq : Real.sqrt (C₁ * CR) * Real.sqrt (C₁ * CR) = C₁ * CR :=
    Real.mul_self_sqrt (by positivity)
  calc |⟪kpSec hK r z, pr_U Tx r r' (kpSecL hK r' z')⟫_ℝ|
      ≤ ‖kpSec hK r z‖ * ‖pr_U Tx r r' (kpSecL hK r' z')‖ := h1
    _ ≤ (Real.sqrt (C₁ * CR) / R) *
          ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
            (Real.sqrt (C₁ * CR) / R)) :=
        mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
    _ = C₁ * CR * (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) / R ^ 2 := by
        have e1 : (Real.sqrt (C₁ * CR) / R) *
            ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
              (Real.sqrt (C₁ * CR) / R))
            = (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
              (Real.sqrt (C₁ * CR) * Real.sqrt (C₁ * CR)) / R ^ 2 := by ring
        rw [e1, hsq]
        ring
    _ ≤ C₂ / R ^ 2 := by
        apply div_le_div_of_nonneg_right hC₂ (by positivity)

/-- `uIcc` monotonicity in the right endpoint. -/
lemma m4_uIcc_subset_uIcc_right {s t r : ℝ} (hr : r ∈ Set.uIcc s t) :
    Set.uIcc s r ⊆ Set.uIcc s t := by
  intro x hx
  rw [Set.mem_uIcc] at hr hx ⊢
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h3, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, h4⟩

/-- Short-time bound on `kpC`: for `|t - s| ≤ R` the time integration gains one power of `R`. -/
lemma m4_kpC_bound_short (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {T0 R C₁ C₂ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hC10 : 0 ≤ C₁) (hC20 : 0 ≤ C₂)
    (hsup : ∀ r z z', |Kx r z z'| ≤ C₁ / R ^ 2)
    (hB : ∀ r ∈ Set.Icc (0 : ℝ) T0, ∀ r' ∈ Set.Icc (0 : ℝ) T0,
      ∀ z z' : Phase, |kpB hK Tx r r' z z'| ≤ C₂ / R ^ 2)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (hshort : |t - s| ≤ R) :
    ∀ z z' : Phase, |kpC hK Tx t s z z'| ≤ (C₁ + C₂) / R := by
  intro z z'
  have hmem : ∀ r ∈ Set.uIcc s t, r ∈ Set.Icc (0 : ℝ) T0 := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h1 : |∫ r in s..t, Kx r z z'| ≤ (C₁ / R ^ 2) * |t - s| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => by
      rw [Real.norm_eq_abs]; exact hsup r z z')
  have hinner : ∀ r ∈ Set.uIcc s t,
      ‖∫ r' in s..r, kpB hK Tx r r' z z'‖ ≤ (C₂ / R ^ 2) * |t - s| := by
    intro r hr
    have hle : ‖∫ r' in s..r, kpB hK Tx r r' z z'‖ ≤ (C₂ / R ^ 2) * |r - s| := by
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r' hr' => by
        have hmem' : r' ∈ Set.Icc (0 : ℝ) T0 :=
          hmem r' (m4_uIcc_subset_uIcc_right hr (Set.uIoc_subset_uIcc hr'))
        rw [Real.norm_eq_abs]
        exact hB r (hmem r hr) r' hmem' z z')
    have hsub : |r - s| ≤ |t - s| := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    calc ‖∫ r' in s..r, kpB hK Tx r r' z z'‖ ≤ (C₂ / R ^ 2) * |r - s| := hle
      _ ≤ (C₂ / R ^ 2) * |t - s| := mul_le_mul_of_nonneg_left hsub (by positivity)
  have h2 : |∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z'| ≤ (C₂ / R ^ 2) * |t - s| ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (f := fun r => ∫ r' in s..r, kpB hK Tx r r' z z') (C := (C₂ / R ^ 2) * |t - s|)
      (fun r hr => hinner r (Set.uIoc_subset_uIcc hr))
    rw [← Real.norm_eq_abs]
    calc ‖∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z'‖
        ≤ ((C₂ / R ^ 2) * |t - s|) * |t - s| := h
      _ = (C₂ / R ^ 2) * |t - s| ^ 2 := by ring
  have hsplit : kpC hK Tx t s z z' =
      -(∫ r in s..t, Kx r z z') + ∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z' := rfl
  rw [hsplit]
  have h3 : |-(∫ r in s..t, Kx r z z') + ∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z'| ≤
      (C₁ / R ^ 2) * |t - s| + (C₂ / R ^ 2) * |t - s| ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have h4 : (C₁ / R ^ 2) * |t - s| ≤ C₁ / R := by
    have hts0 : 0 ≤ |t - s| := abs_nonneg _
    calc (C₁ / R ^ 2) * |t - s| ≤ (C₁ / R ^ 2) * R :=
          mul_le_mul_of_nonneg_left hshort (by positivity)
      _ = C₁ / R := by field_simp
  have h5 : (C₂ / R ^ 2) * |t - s| ^ 2 ≤ C₂ / R := by
    have hsq : |t - s| ^ 2 ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hshort 2
      simpa using this
    calc (C₂ / R ^ 2) * |t - s| ^ 2 ≤ (C₂ / R ^ 2) * R ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = C₂ := by field_simp
      _ ≤ C₂ / R := by
          rw [le_div_iff₀ hR]
          nlinarith [hC20]
  have hsum : C₁ / R + C₂ / R = (C₁ + C₂) / R := by ring
  exact h3.trans (by linarith)

omit [IsProbabilityMeasure μ] in
/-- Convert a `lintegral` bound on `‖f‖ₑ` into a real integral bound on `|f|`. -/
lemma m4_abs_integral_le_of_lintegral {g : Phase → ℝ} (hg : Continuous g) {CR : ℝ} (hCR0 : 0 ≤ CR)
    (h : ∫⁻ w : Phase, ‖g w‖ₑ ∂μ ≤ ENNReal.ofReal CR) :
    ∫ w : Phase, |g w| ∂μ ≤ CR := by
  have hmeas : AEStronglyMeasurable (fun w : Phase => |g w|) μ := hg.abs.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[μ] fun w : Phase => |g w| := ae_of_all _ fun w => abs_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have h1 : ∫⁻ w : Phase, ENNReal.ofReal |g w| ∂μ ≤ ENNReal.ofReal CR := by
    refine le_trans (lintegral_mono fun w => ?_) h
    rw [← Real.eNorm_eq_ofReal_abs]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal hCR0] at h2


/-- Full-range bound on `kpC`: `|kpC t s z z'| ≤ (T0 C₁ + T0² C₂)/R²` for all `s,t ∈ [0,T0]`. -/
lemma m4_kpC_bound_all (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {T0 R C₁ C₂ : ℝ} (hR : 0 < R) (hT0 : 0 ≤ T0)
    (hC10 : 0 ≤ C₁) (hC20 : 0 ≤ C₂)
    (hsup : ∀ r z z', |Kx r z z'| ≤ C₁ / R ^ 2)
    (hB : ∀ r ∈ Set.Icc (0 : ℝ) T0, ∀ r' ∈ Set.Icc (0 : ℝ) T0,
      ∀ z z' : Phase, |kpB hK Tx r r' z z'| ≤ C₂ / R ^ 2)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    ∀ z z' : Phase, |kpC hK Tx t s z z'| ≤ (T0 * C₁ + T0 ^ 2 * C₂) / R ^ 2 := by
  intro z z'
  have hlen : |t - s| ≤ T0 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hmem : ∀ r ∈ Set.uIcc s t, r ∈ Set.Icc (0 : ℝ) T0 := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h1 : |∫ r in s..t, Kx r z z'| ≤ (C₁ / R ^ 2) * |t - s| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => by
      rw [Real.norm_eq_abs]; exact hsup r z z')
  have hinner : ∀ r ∈ Set.uIcc s t,
      ‖∫ r' in s..r, kpB hK Tx r r' z z'‖ ≤ (C₂ / R ^ 2) * |t - s| := by
    intro r hr
    have hle : ‖∫ r' in s..r, kpB hK Tx r r' z z'‖ ≤ (C₂ / R ^ 2) * |r - s| := by
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r' hr' => by
        have hmem' : r' ∈ Set.Icc (0 : ℝ) T0 :=
          hmem r' (m4_uIcc_subset_uIcc_right hr (Set.uIoc_subset_uIcc hr'))
        rw [Real.norm_eq_abs]
        exact hB r (hmem r hr) r' hmem' z z')
    have hsub : |r - s| ≤ |t - s| := by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact hle.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  have h2 : |∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z'| ≤ (C₂ / R ^ 2) * |t - s| ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (f := fun r => ∫ r' in s..r, kpB hK Tx r r' z z') (C := (C₂ / R ^ 2) * |t - s|)
      (fun r hr => hinner r (Set.uIoc_subset_uIcc hr))
    rw [← Real.norm_eq_abs]
    calc ‖∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z'‖
        ≤ ((C₂ / R ^ 2) * |t - s|) * |t - s| := h
      _ = (C₂ / R ^ 2) * |t - s| ^ 2 := by ring
  have hsplit : kpC hK Tx t s z z' =
      -(∫ r in s..t, Kx r z z') + ∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z' := rfl
  rw [hsplit]
  have h3 : |-(∫ r in s..t, Kx r z z') + ∫ r in s..t, ∫ r' in s..r, kpB hK Tx r r' z z'| ≤
      (C₁ / R ^ 2) * |t - s| + (C₂ / R ^ 2) * |t - s| ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  have ht0 : 0 ≤ T0 := hT0
  have h4 : (C₁ / R ^ 2) * |t - s| ≤ (T0 * C₁) / R ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [hlen, hC10]) (by positivity)
  have h5 : (C₂ / R ^ 2) * |t - s| ^ 2 ≤ (T0 ^ 2 * C₂) / R ^ 2 := by
    have hs2 : |t - s| ^ 2 ≤ T0 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlen 2
      simpa using this
    rw [div_mul_eq_mul_div, mul_comm C₂]
    exact div_le_div_of_nonneg_right (by nlinarith [hs2, hC20]) (by positivity)
  have hsum : (T0 * C₁) / R ^ 2 + (T0 ^ 2 * C₂) / R ^ 2 = (T0 * C₁ + T0 ^ 2 * C₂) / R ^ 2 := by
    ring
  linarith [h3, h4, h5, hsum]


end General

section Unique

variable {μ : Measure Phase}

/-- Uniqueness of the operator representing a kernel. -/
lemma m4_represents_unique {K : Phase → Phase → ℝ} {T T' : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator K T) (hT' : RepresentsIntegralOperator K T') :
    T = T' := by
  refine ContinuousLinearMap.ext fun φ => ?_
  apply Lp.ext
  filter_upwards [hT φ, hT' φ] with x h1 h2
  rw [h1, h2]

end Unique

end RieszChaos.ProofsB.M6
