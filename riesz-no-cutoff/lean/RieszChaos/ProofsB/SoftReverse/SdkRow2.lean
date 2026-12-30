module

public import RieszChaos.ProofsB.SoftReverse.SdkRow1

/-! # Lintegral marginals and the row bound for the spatial density (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- The uniform constant `∫ (1+‖v‖)^{-14} dv`. -/
noncomputable def sdkK14 : ℝ := ∫ v : Pos, (1 + ‖v‖) ^ (-(14 : ℝ))

lemma sdk_K14_integrable : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(14 : ℝ))) (volume : Measure Pos) :=
  integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 14) (by simp; norm_num)

/-- Uniform bound on the spatial density: `ρ_t(y) ≤ 2⁷ C K₁₄`. -/
lemma sdk_density_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T) (y : Pos) :
    spatialDensity g t y ≤ C * 2 ^ 7 * sdkK14 := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hgv : ∀ v : Pos, ‖g t (y, v)‖ ≤ C * 2 ^ 7 * (1 + ‖v‖) ^ (-(14 : ℝ)) := by
    intro v
    have h0 := hD.decay 0 (by norm_num) t ht (y, v)
    rw [norm_iteratedFDeriv_zero] at h0
    have hJ : 0 < japaneseBracket (y, v) := by
      unfold japaneseBracket
      exact Real.sqrt_pos.2 (by unfold phaseNormSq; positivity)
    have hJ2 : japaneseBracket (y, v) ^ 2 = 1 + phaseNormSq (y, v) := by
      unfold japaneseBracket
      rw [Real.sq_sqrt (by unfold phaseNormSq; positivity)]
    have hpN : (1 + ‖v‖) ^ 2 ≤ 2 * (1 + phaseNormSq (y, v)) := by
      unfold phaseNormSq
      nlinarith [norm_nonneg v, norm_nonneg y, sq_nonneg (‖v‖ - 1), sq_nonneg ‖y‖]
    have hpow : (1 + ‖v‖) ^ 14 ≤ 2 ^ 7 * japaneseBracket (y, v) ^ 14 := by
      have h1 : (1 + ‖v‖) ^ 14 = ((1 + ‖v‖) ^ 2) ^ 7 := by ring
      have h2 : japaneseBracket (y, v) ^ 14 = (japaneseBracket (y, v) ^ 2) ^ 7 := by ring
      rw [h1, h2, hJ2]
      have := pow_le_pow_left₀ (by positivity) (hpN) 7
      calc ((1 + ‖v‖) ^ 2) ^ 7 ≤ (2 * (1 + phaseNormSq (y, v))) ^ 7 := this
        _ = 2 ^ 7 * (1 + phaseNormSq (y, v)) ^ 7 := by ring
    have hbound : ‖g t (y, v)‖ ≤ C * 2 ^ 7 * (1 + ‖v‖) ^ (-(14 : ℝ)) := by
      have hpos : 0 < (1 + ‖v‖) ^ (14 : ℕ) := pow_pos (by positivity) _
      rw [show (-(14 : ℝ)) = -((14 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
      have hJ14 : 0 < japaneseBracket (y, v) ^ 14 := pow_pos hJ 14
      nlinarith [h0, hpow, mul_nonneg hC0 (norm_nonneg (g t (y, v)))]
    exact hbound
  unfold spatialDensity
  calc ∫ v : Pos, g t (y, v) ≤ ∫ v : Pos, C * 2 ^ 7 * (1 + ‖v‖) ^ (-(14 : ℝ)) :=
        integral_mono (hD.classical.spatialDensity_integrable t ht y)
          (sdk_K14_integrable.const_mul (C * 2 ^ 7)) (fun v => le_trans (le_abs_self _)
            (by rw [← Real.norm_eq_abs]; exact hgv v))
    _ = C * 2 ^ 7 * sdkK14 := by
        unfold sdkK14; rw [integral_const_mul]

/-- The lintegral marginal: `∫⁻ F(w.1) dμ_t(w) = ∫⁻ ρ_t(y) F(y) dy`. -/
lemma sdk_lint_marg {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {F : Pos → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w : Phase, F w.1 ∂(vlasovMeasure g t) =
      ∫⁻ y : Pos, ENNReal.ofReal (spatialDensity g t y) * F y := by
  unfold vlasovMeasure
  have hc : Continuous (g t) := (hD.regularity.slice_contDiff t ht).continuous
  have hdm : Measurable (fun w : Phase => ENNReal.ofReal (g t w)) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  have key := lintegral_withDensity_eq_lintegral_mul (volume : Measure Phase) hdm
    (hF.comp measurable_fst)
  rw [show (∫⁻ w : Phase, F w.1 ∂(volume.withDensity fun z => ENNReal.ofReal (g t z))) =
      ∫⁻ w : Phase, (F ∘ Prod.fst) w ∂(volume.withDensity fun z => ENNReal.ofReal (g t z)) from rfl,
    key]
  rw [Measure.volume_eq_prod, lintegral_prod]
  · congr 1
    funext y
    have hm : Measurable (fun v : Pos => ENNReal.ofReal (g t (y, v))) :=
      ENNReal.measurable_ofReal.comp ((hc.comp (continuous_const.prodMk continuous_id)).measurable)
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [lintegral_mul_const _ hm]
    congr 1
    unfold spatialDensity
    rw [ofReal_integral_eq_lintegral_ofReal (hD.classical.spatialDensity_integrable t ht y)
      (Filter.Eventually.of_forall fun v => (hD.pos t ht _).le)]
  · exact ((hdm.comp measurable_id).mul (hF.comp measurable_fst)).aemeasurable

lemma sdk_G_measurable : Measurable sdkG :=
  (measurable_norm.pow_const _).indicator measurableSet_ball

/-- The row bound for the density against `E₂ + 1`. -/
lemma sdk_row_E2 {d M : ℝ} (hd : 0 < d) (ρ : Pos → ℝ) (hρm : Measurable ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρM : ∀ y, ρ y ≤ M) (hM : 0 ≤ M)
    (hρI : ∫⁻ y : Pos, ENNReal.ofReal (ρ y) ≤ 1) (x : Pos) :
    ∫⁻ y : Pos, ENNReal.ofReal (ρ y) * ENNReal.ofReal (sdyE 2 d (y - x) + 1) ≤
      2 + ENNReal.ofReal M * sdkK0 := by
  have hpt : ∀ᵐ y ∂(volume : Measure Pos), ENNReal.ofReal (ρ y) * ENNReal.ofReal (sdyE 2 d (y - x) + 1) ≤
      2 * ENNReal.ofReal (ρ y) + ENNReal.ofReal M * ENNReal.ofReal (sdkG (y - x)) := by
    have hae : ∀ᵐ y ∂(volume : Measure Pos), y ≠ x := by
      rw [ae_iff]; simp
    filter_upwards [hae] with y hy
    have hu : y - x ≠ 0 := sub_ne_zero.2 hy
    have hE := sdk_E2_le_one_add_G hd hu
    have hG0 := sdk_G_nonneg (y - x)
    rw [← ENNReal.ofReal_mul (hρ0 y)]
    have hineq : ρ y * (sdyE 2 d (y - x) + 1) ≤ 2 * ρ y + M * sdkG (y - x) := by
      have h1 : ρ y * (sdyE 2 d (y - x) + 1) ≤ ρ y * (2 + sdkG (y - x)) :=
        mul_le_mul_of_nonneg_left (by linarith) (hρ0 y)
      have h2 : ρ y * sdkG (y - x) ≤ M * sdkG (y - x) :=
        mul_le_mul_of_nonneg_right (hρM y) hG0
      nlinarith
    calc ENNReal.ofReal (ρ y * (sdyE 2 d (y - x) + 1))
        ≤ ENNReal.ofReal (2 * ρ y + M * sdkG (y - x)) := ENNReal.ofReal_le_ofReal hineq
      _ = ENNReal.ofReal (2 * ρ y) + ENNReal.ofReal (M * sdkG (y - x)) :=
          ENNReal.ofReal_add (by linarith [hρ0 y]) (mul_nonneg hM hG0)
      _ = 2 * ENNReal.ofReal (ρ y) + ENNReal.ofReal M * ENNReal.ofReal (sdkG (y - x)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hM]
          norm_num
  have m1 : Measurable (fun y : Pos => ENNReal.ofReal (ρ y)) := ENNReal.measurable_ofReal.comp hρm
  have m2 : Measurable (fun y : Pos => ENNReal.ofReal (sdkG (y - x))) :=
    ENNReal.measurable_ofReal.comp (sdk_G_measurable.comp (measurable_id.sub_const x))
  calc ∫⁻ y : Pos, ENNReal.ofReal (ρ y) * ENNReal.ofReal (sdyE 2 d (y - x) + 1)
      ≤ ∫⁻ y : Pos, (2 * ENNReal.ofReal (ρ y) + ENNReal.ofReal M * ENNReal.ofReal (sdkG (y - x))) :=
        lintegral_mono_ae hpt
    _ = 2 * (∫⁻ y : Pos, ENNReal.ofReal (ρ y)) + ENNReal.ofReal M *
          (∫⁻ y : Pos, ENNReal.ofReal (sdkG (y - x))) := by
        rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul 2 m1,
          lintegral_const_mul (ENNReal.ofReal M) m2]
    _ ≤ 2 + ENNReal.ofReal M * sdkK0 := by
        have hG : ∫⁻ y : Pos, ENNReal.ofReal (sdkG (y - x)) = sdkK0 :=
          lintegral_sub_right_eq_self (fun u : Pos => ENNReal.ofReal (sdkG u)) x
        rw [hG]
        have h2 : 2 * ∫⁻ y : Pos, ENNReal.ofReal (ρ y) ≤ 2 := by
          calc 2 * ∫⁻ y : Pos, ENNReal.ofReal (ρ y) ≤ 2 * 1 := by gcongr
            _ = 2 := by norm_num
        exact add_le_add h2 le_rfl

end RieszChaos.ProofsB
