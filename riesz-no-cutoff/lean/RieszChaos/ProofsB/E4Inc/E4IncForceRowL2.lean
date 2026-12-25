module

public import RieszChaos.Proofs.BeKernel
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.ProofsB.SoftFlowTransport
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple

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

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Density weight for a `SoftProfileCoulomb` profile: the phase-space row
integral is controlled by the spatial weight `bkA`. -/
private lemma soft_bk_weight
    (hf : SoftProfileCoulomb T0 f) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ s ∈ softTimeInterval T0, ∀ g : Pos → ℝ≥0∞, Measurable g →
      ∀ x : Pos, ∫⁻ w, g (x - w.1) ∂(vlasovMeasure f s) ≤
        c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by
  obtain ⟨C, hC0, hC⟩ := ecm1_decay_value hf
  have hpt : ∀ t ∈ softTimeInterval T0, ∀ w : Phase,
      f t w ≤ C * 2 ^ 8 * (bkA w.1 * bkA w.2) := by
    intro t ht w
    calc f t w ≤ ‖f t w‖ := Real.le_norm_self _
      _ ≤ C * japaneseBracket w ^ (-(8 : ℝ)) := hC t ht w
      _ ≤ C * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) hC0
      _ = C * 2 ^ 8 * (bkA w.1 * bkA w.2) := by unfold bkA; ring
  have hcc : 0 ≤ C * 2 ^ 8 := mul_nonneg hC0 (by positivity)
  refine ⟨ENNReal.ofReal (C * 2 ^ 8) * (∫⁻ v, ENNReal.ofReal (bkA v)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top bkA_integral_lt_top, ?_⟩
  intro s hs g hg x
  have hA : Measurable (fun y : Pos => ENNReal.ofReal (bkA y)) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  have hF : Measurable (fun y : Pos => g (x - y) * ENNReal.ofReal (bkA y)) :=
    (hg.comp (measurable_const.sub measurable_id)).mul hA
  have hG : Measurable (fun v : Pos => ENNReal.ofReal (bkA v)) := hA
  have hdens : ∫⁻ w, g (x - w.1) ∂(vlasovMeasure f s) =
      ∫⁻ w, ENNReal.ofReal (f s w) * g (x - w.1) ∂(volume : Measure Phase) :=
    lintegral_withDensity_eq_lintegral_mul _ (ecm1_density_measurable hf hs)
      (hg.comp (measurable_const.sub measurable_fst))
  have hprod : ∫⁻ w : Phase, (g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2)
      ∂(volume : Measure Phase) =
      (∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) * (∫⁻ v, ENNReal.ofReal (bkA v)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable
  rw [hdens]
  calc ∫⁻ w, ENNReal.ofReal (f s w) * g (x - w.1) ∂(volume : Measure Phase)
      ≤ ∫⁻ w, ENNReal.ofReal (C * 2 ^ 8) *
          ((g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2))
          ∂(volume : Measure Phase) := by
        refine lintegral_mono fun w => ?_
        have h1 : ENNReal.ofReal (f s w) ≤
            ENNReal.ofReal (C * 2 ^ 8) * (ENNReal.ofReal (bkA w.1) * ENNReal.ofReal (bkA w.2)) := by
          rw [← ENNReal.ofReal_mul (bkA_nonneg w.1), ← ENNReal.ofReal_mul hcc]
          exact ENNReal.ofReal_le_ofReal (hpt s hs w)
        calc ENNReal.ofReal (f s w) * g (x - w.1)
            ≤ (ENNReal.ofReal (C * 2 ^ 8) * (ENNReal.ofReal (bkA w.1) *
                ENNReal.ofReal (bkA w.2))) * g (x - w.1) := by gcongr
          _ = ENNReal.ofReal (C * 2 ^ 8) * ((g (x - w.1) * ENNReal.ofReal (bkA w.1)) *
                ENNReal.ofReal (bkA w.2)) := by ring
    _ = ENNReal.ofReal (C * 2 ^ 8) * ((∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) *
          (∫⁻ v, ENNReal.ofReal (bkA v))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod]
    _ = ENNReal.ofReal (C * 2 ^ 8) * (∫⁻ v, ENNReal.ofReal (bkA v)) *
          ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by ring

/-- Squared `L²` row bound for the regularised Coulomb kernel at a
`SoftProfileCoulomb` profile: for `0 < R ≤ 1`, uniformly in the base point
`x` and in time `s ∈ [0,T0]`,
`∫⁻ w, |K^R(x - w.1)|² dμ_s(w) ≤ K R⁻¹`. -/
theorem soft_regularisedKernel_sq_row_le
    (hf : SoftProfileCoulomb T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ s ∈ softTimeInterval T0, ∀ x : Pos,
        ∫⁻ w : Phase, ENNReal.ofReal (‖regularisedKernel 2 χ R (x - w.1)‖ ^ 2)
          ∂(vlasovMeasure f s) ≤ K * ENNReal.ofReal R⁻¹ := by
  obtain ⟨c, hc, hw⟩ := soft_bk_weight hf
  have hA : ∫⁻ y, ENNReal.ofReal (bkA y) < ⊤ := bkA_integral_lt_top
  refine ⟨c * ((∫⁻ x, bkOutW x) + ∫⁻ y, ENNReal.ofReal (bkA y)),
    ENNReal.mul_lt_top hc (ENNReal.add_lt_top.2 ⟨bk_outW_integral_lt_top, hA⟩), ?_⟩
  intro R hR hR1 s hs x
  have hmeas : Measurable (fun u : Pos =>
      ENNReal.ofReal (‖regularisedKernel 2 χ R u‖ ^ 2)) :=
    (((pr_regKernel_measurable (α := 2) hχ hR).norm).pow_const 2).ennreal_ofReal
  refine (hw s hs _ hmeas x).trans ?_
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hpt : ∀ y : Pos,
      ENNReal.ofReal (‖regularisedKernel 2 χ R (x - y)‖ ^ 2) * ENNReal.ofReal (bkA y) ≤
        bkAnn R (x - y) + ENNReal.ofReal (bkA y) := by
    intro y
    have hle1 : ‖regularisedKernel 2 χ R (x - y)‖ ≤ ‖bkKb 2 R (x - y)‖ := by
      unfold bkKb
      by_cases h : R < ‖x - y‖
      · simp [h]
        exact ecm1_regKernel_le_riesz hχ R (x - y)
      · simp [h]
        have hnorm : ‖x - y‖ ≤ R := le_of_not_gt h
        rw [regularisedKernel_eq_zero_of_norm_le hχ hR hnorm]
    have hsq : ENNReal.ofReal (‖regularisedKernel 2 χ R (x - y)‖ ^ 2) ≤
        ENNReal.ofReal (‖bkKb 2 R (x - y)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hle1 2)
    have hb := bk_Kb_sq_le hα (by norm_num : (2 : ℝ) ≤ 2) hR (x - y)
    calc ENNReal.ofReal (‖regularisedKernel 2 χ R (x - y)‖ ^ 2) * ENNReal.ofReal (bkA y)
        ≤ (bkAnn R (x - y) + bkOut (x - y)) * ENNReal.ofReal (bkA y) :=
          mul_le_mul' (hsq.trans hb) le_rfl
      _ = bkAnn R (x - y) * ENNReal.ofReal (bkA y) +
            bkOut (x - y) * ENNReal.ofReal (bkA y) := add_mul _ _ _
      _ ≤ bkAnn R (x - y) + ENNReal.ofReal (bkA y) :=
          add_le_add (mul_le_of_le_one_right zero_le
              (ENNReal.ofReal_le_one.2 (bkA_le_one y)))
            (mul_le_of_le_one_left zero_le (bkOut_le_one _))
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R⁻¹ := by
    have : 1 ≤ R⁻¹ := by
      have := one_div_le_one_div_of_le hR hR1
      simpa using this
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal this
  have hmeasA : Measurable (fun y : Pos => bkAnn R (x - y)) :=
    (bkAnn_measurable R).comp (measurable_const.sub measurable_id)
  calc c * ∫⁻ y, ENNReal.ofReal (‖regularisedKernel 2 χ R (x - y)‖ ^ 2) *
        ENNReal.ofReal (bkA y)
      ≤ c * ∫⁻ y, (bkAnn R (x - y) + ENNReal.ofReal (bkA y)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = c * ((∫⁻ u, bkAnn R u) + ∫⁻ y, ENNReal.ofReal (bkA y)) := by
        rw [lintegral_add_left' hmeasA.aemeasurable,
          lintegral_sub_left_eq_self (μ := (volume : Measure Pos)) (bkAnn R) x]
    _ ≤ c * (ENNReal.ofReal R⁻¹ * (∫⁻ x, bkOutW x) +
          ENNReal.ofReal R⁻¹ * ∫⁻ y, ENNReal.ofReal (bkA y)) :=
        mul_le_mul_of_nonneg_left (add_le_add (bk_annulus_lintegral hR hR1)
          (le_mul_of_one_le_left zero_le hone)) zero_le
    _ = c * ((∫⁻ x, bkOutW x) + ∫⁻ y, ENNReal.ofReal (bkA y)) *
          ENNReal.ofReal R⁻¹ := by ring

/-- Physical `L²` row bound for the regularised force kernel `K^R - E^R`:
for `0 < R ≤ 1`, uniformly in `s ∈ [0,T0]` and in the phase point `x`,
`∫ |regularisedForceKernel 2 χ R f s x z|² dμ_s(z) ≤ C₀ R⁻¹`. -/
theorem regularisedForceKernel_row_sq_le
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ s ∈ softTimeInterval T0, ∀ x : Phase,
        ∫ z : Phase, ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2
          ∂(vlasovMeasure f s) ≤ C0 * R ^ (-1 : ℝ) := by
  obtain ⟨K, hKtop, hKrow⟩ := soft_regularisedKernel_sq_row_le hf hχ
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound hf hT0 hχ
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  refine ⟨2 * K.toReal + 2 * CE ^ 2, by positivity, ?_⟩
  intro R hR hR1 s hs x
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    SoftProfileCoulomb.isProbabilityMeasure_vlasovMeasure hf hT0 hs
  have hRinv : R ^ (-1 : ℝ) = R⁻¹ := Real.rpow_neg_one R
  rw [hRinv]
  have hraw : ∫ w : Phase, ‖regularisedKernel 2 χ R (x.1 - w.1)‖ ^ 2
      ∂(vlasovMeasure f s) ≤ K.toReal * R⁻¹ := by
    have hnn : 0 ≤ᵐ[vlasovMeasure f s] fun w : Phase =>
        ‖regularisedKernel 2 χ R (x.1 - w.1)‖ ^ 2 :=
      Filter.Eventually.of_forall fun w => sq_nonneg _
    have hKm : Measurable (fun w : Phase => regularisedKernel 2 χ R (x.1 - w.1)) :=
      (pr_regKernel_measurable (α := 2) hχ hR).comp
        (measurable_const.sub (measurable_fst : Measurable fun w : Phase => w.1))
    have hmeas : AEStronglyMeasurable (fun w : Phase =>
        ‖regularisedKernel 2 χ R (x.1 - w.1)‖ ^ 2) (vlasovMeasure f s) :=
      ((hKm.norm).pow_const 2).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    have hle := hKrow R hR hR1 s hs x.1
    have hne : (K * ENNReal.ofReal R⁻¹) ≠ ⊤ :=
      (ENNReal.mul_lt_top hKtop ENNReal.ofReal_lt_top).ne
    have hto := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hR.le)] at hto
    exact hto
  have hpt : ∀ z : Phase,
      ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2 ≤
        2 * ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 + 2 * CE ^ 2 := by
    intro z
    have hsub : ‖regularisedForceKernel 2 χ R f s x z‖ =
        ‖regularisedKernel 2 χ R (x.1 - z.1) -
          regularisedRieszField 2 χ R f s x.1‖ := rfl
    rw [hsub]
    have h1 : ‖regularisedKernel 2 χ R (x.1 - z.1) -
          regularisedRieszField 2 χ R f s x.1‖ ≤
        ‖regularisedKernel 2 χ R (x.1 - z.1)‖ +
          ‖regularisedRieszField 2 χ R f s x.1‖ := norm_sub_le _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖regularisedKernel 2 χ R (x.1 - z.1)‖ +
          ‖regularisedRieszField 2 χ R f s x.1‖) ^ 2 ≤
        2 * (‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 +
          ‖regularisedRieszField 2 χ R f s x.1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖regularisedKernel 2 χ R (x.1 - z.1)‖ -
        ‖regularisedRieszField 2 χ R f s x.1‖)]
    have hE := hCE R s hs x.1
    have hE2 : ‖regularisedRieszField 2 χ R f s x.1‖ ^ 2 ≤ CE ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hE 2
    nlinarith
  have hGm : Measurable (fun u : Pos => regularisedKernel 2 χ R u) :=
    pr_regKernel_measurable (α := 2) hχ hR
  have hKm : Measurable (fun z : Phase => regularisedKernel 2 χ R (x.1 - z.1)) :=
    hGm.comp (measurable_const.sub (measurable_fst : Measurable fun z : Phase => z.1))
  have hEm : Measurable (fun u : Pos => regularisedRieszField 2 χ R f s u) := by
    have h := ecm1_kernel_field_measurable hf hs hGm
    simpa [regularisedRieszField] using h
  have hLm : Measurable (fun z : Phase =>
      ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2) := by
    have hsub : Measurable (fun z : Phase => regularisedKernel 2 χ R (x.1 - z.1) -
        regularisedRieszField 2 χ R f s x.1) := hKm.sub measurable_const
    have hnorm : Measurable (fun z : Phase =>
        ‖regularisedForceKernel 2 χ R f s x z‖) := by
      simpa [regularisedForceKernel, position] using hsub.norm
    exact hnorm.pow_const 2
  have hKnorm : ∀ z : Phase, ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ≤ R ^ (-2 : ℝ) :=
    fun z => pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR (x.1 - z.1)
  have hLnorm : ∀ z : Phase,
      ‖regularisedForceKernel 2 χ R f s x z‖ ≤ R ^ (-2 : ℝ) + CE := by
    intro z
    have hsub : ‖regularisedForceKernel 2 χ R f s x z‖ =
        ‖regularisedKernel 2 χ R (x.1 - z.1) -
          regularisedRieszField 2 χ R f s x.1‖ := rfl
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (hKnorm z) (hCE R s hs x.1))
  have hKint : Integrable (fun z : Phase =>
      ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2) (vlasovMeasure f s) := by
    refine integrable_bdd_prob ((hKm.norm).pow_const 2) (C := (R ^ (-2 : ℝ)) ^ 2) fun z => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hKnorm z) 2
  have hLint : Integrable (fun z : Phase =>
      ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2) (vlasovMeasure f s) := by
    refine integrable_bdd_prob hLm (C := (R ^ (-2 : ℝ) + CE) ^ 2) fun z => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hLnorm z) 2
  have hRHSint : Integrable (fun z : Phase =>
      2 * ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 + 2 * CE ^ 2)
      (vlasovMeasure f s) :=
    (hKint.const_mul 2).add (integrable_const _)
  have hmono := integral_mono hLint hRHSint hpt
  have hRHSval : ∫ z : Phase,
      (2 * ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 + 2 * CE ^ 2)
        ∂(vlasovMeasure f s) =
      2 * (∫ z : Phase, ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2
        ∂(vlasovMeasure f s)) + 2 * CE ^ 2 := by
    rw [integral_add (hKint.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul]
    ring
  have hge1 : 1 ≤ R⁻¹ := by
    have := one_div_le_one_div_of_le hR hR1
    simpa using this
  calc ∫ z : Phase, ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2
        ∂(vlasovMeasure f s)
      ≤ ∫ z : Phase, (2 * ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 + 2 * CE ^ 2)
          ∂(vlasovMeasure f s) := hmono
    _ = 2 * (∫ z : Phase, ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2
          ∂(vlasovMeasure f s)) + 2 * CE ^ 2 := hRHSval
    _ ≤ 2 * (K.toReal * R⁻¹) + 2 * CE ^ 2 := by gcongr
    _ ≤ (2 * K.toReal + 2 * CE ^ 2) * R⁻¹ := by
        nlinarith [sq_nonneg CE, hCE0, hK0, hge1]

/-- Physical `L²` column bound for the regularised force kernel `K^R - E^R`. -/
theorem regularisedForceKernel_col_sq_le
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ s ∈ softTimeInterval T0, ∀ z : Phase,
        ∫ x : Phase, ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2
          ∂(vlasovMeasure f s) ≤ C0 * R ^ (-1 : ℝ) := by
  obtain ⟨K, hKtop, hKrow⟩ := soft_regularisedKernel_sq_row_le hf hχ
  obtain ⟨CE, hCE0, hCE⟩ := ecm1_regField_bound hf hT0 hχ
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  refine ⟨2 * K.toReal + 2 * CE ^ 2, by positivity, ?_⟩
  intro R hR hR1 s hs z
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    SoftProfileCoulomb.isProbabilityMeasure_vlasovMeasure hf hT0 hs
  have hRinv : R ^ (-1 : ℝ) = R⁻¹ := Real.rpow_neg_one R
  rw [hRinv]
  have hraw : ∫ x : Phase, ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2
      ∂(vlasovMeasure f s) ≤ K.toReal * R⁻¹ := by
    have hcongr : (fun x : Phase => ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2) =
        fun x : Phase => ‖regularisedKernel 2 χ R (z.1 - x.1)‖ ^ 2 := by
      funext x
      rw [show x.1 - z.1 = -(z.1 - x.1) by abel, ecm1_regKernel_norm_neg]
    rw [hcongr]
    have hnn : 0 ≤ᵐ[vlasovMeasure f s] fun w : Phase =>
        ‖regularisedKernel 2 χ R (z.1 - w.1)‖ ^ 2 :=
      Filter.Eventually.of_forall fun w => sq_nonneg _
    have hKm : Measurable (fun w : Phase => regularisedKernel 2 χ R (z.1 - w.1)) :=
      (pr_regKernel_measurable (α := 2) hχ hR).comp
        (measurable_const.sub (measurable_fst : Measurable fun w : Phase => w.1))
    have hmeas : AEStronglyMeasurable (fun w : Phase =>
        ‖regularisedKernel 2 χ R (z.1 - w.1)‖ ^ 2) (vlasovMeasure f s) :=
      ((hKm.norm).pow_const 2).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    have hle := hKrow R hR hR1 s hs z.1
    have hne : (K * ENNReal.ofReal R⁻¹) ≠ ⊤ :=
      (ENNReal.mul_lt_top hKtop ENNReal.ofReal_lt_top).ne
    have hto := ENNReal.toReal_mono hne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hR.le)] at hto
    exact hto
  have hpt : ∀ x : Phase,
      ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2 ≤
        2 * ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 + 2 * CE ^ 2 := by
    intro x
    have hsub : ‖regularisedForceKernel 2 χ R f s x z‖ =
        ‖regularisedKernel 2 χ R (x.1 - z.1) -
          regularisedRieszField 2 χ R f s x.1‖ := rfl
    rw [hsub]
    have h1 : ‖regularisedKernel 2 χ R (x.1 - z.1) -
          regularisedRieszField 2 χ R f s x.1‖ ≤
        ‖regularisedKernel 2 χ R (x.1 - z.1)‖ +
          ‖regularisedRieszField 2 χ R f s x.1‖ := norm_sub_le _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (‖regularisedKernel 2 χ R (x.1 - z.1)‖ +
          ‖regularisedRieszField 2 χ R f s x.1‖) ^ 2 ≤
        2 * (‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 +
          ‖regularisedRieszField 2 χ R f s x.1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖regularisedKernel 2 χ R (x.1 - z.1)‖ -
        ‖regularisedRieszField 2 χ R f s x.1‖)]
    have hE := hCE R s hs x.1
    have hE2 : ‖regularisedRieszField 2 χ R f s x.1‖ ^ 2 ≤ CE ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hE 2
    nlinarith
  have hGm : Measurable (fun u : Pos => regularisedKernel 2 χ R u) :=
    pr_regKernel_measurable (α := 2) hχ hR
  have hKm : Measurable (fun x : Phase => regularisedKernel 2 χ R (x.1 - z.1)) :=
    hGm.comp ((measurable_fst : Measurable fun x : Phase => x.1).sub measurable_const)
  have hEm : Measurable (fun u : Pos => regularisedRieszField 2 χ R f s u) := by
    have h := ecm1_kernel_field_measurable hf hs hGm
    simpa [regularisedRieszField] using h
  have hLm : Measurable (fun x : Phase =>
      ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2) := by
    have hsub : Measurable (fun x : Phase => regularisedKernel 2 χ R (x.1 - z.1) -
        regularisedRieszField 2 χ R f s x.1) :=
      hKm.sub (hEm.comp (measurable_fst : Measurable fun x : Phase => x.1))
    have hnorm : Measurable (fun x : Phase =>
        ‖regularisedForceKernel 2 χ R f s x z‖) := by
      simpa [regularisedForceKernel, position] using hsub.norm
    exact hnorm.pow_const 2
  have hKnorm : ∀ x : Phase, ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ≤ R ^ (-2 : ℝ) :=
    fun x => pr_regKernel_bound ⟨by norm_num, by norm_num⟩ hχ hR (x.1 - z.1)
  have hLnorm : ∀ x : Phase,
      ‖regularisedForceKernel 2 χ R f s x z‖ ≤ R ^ (-2 : ℝ) + CE := by
    intro x
    have hsub : ‖regularisedForceKernel 2 χ R f s x z‖ =
        ‖regularisedKernel 2 χ R (x.1 - z.1) -
          regularisedRieszField 2 χ R f s x.1‖ := rfl
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (hKnorm x) (hCE R s hs x.1))
  have hKint : Integrable (fun x : Phase =>
      ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2) (vlasovMeasure f s) := by
    refine integrable_bdd_prob ((hKm.norm).pow_const 2) (C := (R ^ (-2 : ℝ)) ^ 2) fun x => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hKnorm x) 2
  have hLint : Integrable (fun x : Phase =>
      ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2) (vlasovMeasure f s) := by
    refine integrable_bdd_prob hLm (C := (R ^ (-2 : ℝ) + CE) ^ 2) fun x => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hLnorm x) 2
  have hRHSint : Integrable (fun x : Phase =>
      2 * ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 + 2 * CE ^ 2)
      (vlasovMeasure f s) :=
    (hKint.const_mul 2).add (integrable_const _)
  have hmono := integral_mono hLint hRHSint hpt
  have hRHSval : ∫ x : Phase,
      (2 * ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 + 2 * CE ^ 2)
        ∂(vlasovMeasure f s) =
      2 * (∫ x : Phase, ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2
        ∂(vlasovMeasure f s)) + 2 * CE ^ 2 := by
    rw [integral_add (hKint.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul]
    ring
  have hge1 : 1 ≤ R⁻¹ := by
    have := one_div_le_one_div_of_le hR hR1
    simpa using this
  calc ∫ x : Phase, ‖regularisedForceKernel 2 χ R f s x z‖ ^ 2
        ∂(vlasovMeasure f s)
      ≤ ∫ x : Phase, (2 * ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2 + 2 * CE ^ 2)
          ∂(vlasovMeasure f s) := hmono
    _ = 2 * (∫ x : Phase, ‖regularisedKernel 2 χ R (x.1 - z.1)‖ ^ 2
          ∂(vlasovMeasure f s)) + 2 * CE ^ 2 := hRHSval
    _ ≤ 2 * (K.toReal * R⁻¹) + 2 * CE ^ 2 := by gcongr
    _ ≤ (2 * K.toReal + 2 * CE ^ 2) * R⁻¹ := by
        nlinarith [sq_nonneg CE, hCE0, hK0, hge1]

end RieszChaos.ProofsB.E4Inc
