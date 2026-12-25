module

public import ChaosF.Final.Proofs.ThbA

/-! # Thermal part, B1 (continued): the core potential is `C^1` with `grad V_eps = -coreForce`.

Statements (`innerSL ℝ v` is the linear form `w ↦ <v,w>`, i.e. the gradient `v`):
* `thb_V_hasFDerivAt`: for `x != 0`, `HasFDerivAt (thb_V zeta eps) (innerSL (-(coreForce zeta eps x))) x`;
* `thb_V_hasFDerivAt_zero`: the same at `x = 0` (where `coreForce 0 = 0`);
* `thb_V_contDiff`: `ContDiff R 1 (thb_V zeta eps)`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology
open scoped ContDiff

lemma thb_norm_hasFDerivAt {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Pos => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h : HasFDerivAt (fun y : Pos => Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hn
  have hfun : (fun y : Pos => ‖y‖) = fun y : Pos => Real.sqrt (‖y‖ ^ 2) :=
    funext fun y => (Real.sqrt_sq (norm_nonneg y)).symm
  rw [hfun]
  refine h.congr_fderiv ?_
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [Real.sqrt_sq (norm_nonneg x)]
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

lemma thb_V_hasFDerivAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (thb_V ζ ε) (innerSL ℝ (-(coreForce ζ ε x))) x := by
  have h := (thb_radial_hasDerivAt hζ hε (norm_pos_iff.2 hx)).comp_hasFDerivAt x (thb_norm_hasFDerivAt hx)
  refine h.congr_fderiv ?_
  rw [coreForce, if_neg hx, thb_eps_pow_m2 hε]
  ext w
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_neg_left,
    real_inner_smul_left]
  ring

/-- `Tendsto (fun y => eps^-2 (|y|/eps)^(1-sigma)) (nhds 0) (nhds 0)`. -/
lemma thb_bound_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun y : Pos => ε⁻¹ * ε⁻¹ * (‖y‖ / ε) ^ (1 - sigmaStar)) (𝓝 0) (𝓝 0) := by
  have hs : (0 : ℝ) < 1 - sigmaStar := by linarith [thb_sigma_bounds.2]
  have hc : Continuous (fun y : Pos => ε⁻¹ * ε⁻¹ * (‖y‖ / ε) ^ (1 - sigmaStar)) :=
    continuous_const.mul ((continuous_norm.div_const ε).rpow_const (fun _ => Or.inr hs.le))
  have h0 := hc.tendsto 0
  simpa [Real.zero_rpow hs.ne'] using h0

lemma thb_g_eq_rpow {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 3 / 4) :
    coreProfile ζ r = r ^ (1 - sigmaStar) := by
  unfold coreProfile
  rw [hζ.one_of_le r hr.le hr1]
  simp

lemma thb_coreForce_norm {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {y : Pos} (hy : y ≠ 0)
    (hy1 : ‖y‖ / ε ≤ 3 / 4) :
    ‖coreForce ζ ε y‖ = ε⁻¹ * ε⁻¹ * (‖y‖ / ε) ^ (1 - sigmaStar) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hr : 0 < ‖y‖ / ε := div_pos hn hε
  rw [coreForce, if_neg hy, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', mul_one,
    thb_eps_pow_m2 hε, thb_g_eq_rpow hζ hr hy1, Real.norm_of_nonneg]
  exact mul_nonneg (mul_nonneg (inv_nonneg.2 hε.le) (inv_nonneg.2 hε.le)) (Real.rpow_nonneg hr.le _)

lemma thb_coreForce_continuous {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (coreForce ζ ε) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hsq : Tendsto (coreForce ζ ε) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (thb_bound_tendsto hε)
      have hball : Tendsto (fun y : Pos => ‖y‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm (E := Pos)).tendsto 0
      filter_upwards [hball.eventually (gt_mem_nhds (show (0 : ℝ) < 3 / 4 * ε by positivity))] with y hy
      by_cases hy0 : y = 0
      · subst hy0
        have h00 : ‖coreForce ζ ε 0‖ = 0 := by simp [coreForce]
        rw [h00]
        positivity
      · have hy1 : ‖y‖ / ε ≤ 3 / 4 := by
          rw [div_le_iff₀ hε]
          linarith
        rw [thb_coreForce_norm hζ hε hy0 hy1]
    have h0 : coreForce ζ ε 0 = 0 := by simp [coreForce]
    rw [ContinuousAt, h0]
    exact hsq
  · have hP' : ContinuousAt (coreProfile ζ) (‖x‖ / ε) :=
      (thb_g_contOn hζ).continuousAt (Ioi_mem_nhds (div_pos (norm_pos_iff.2 hx) hε))
    have hf : ContinuousAt (fun y : Pos => ‖y‖ / ε) x := (continuous_norm.div_const ε).continuousAt
    have hP : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖ / ε)) x :=
      ContinuousAt.comp (f := fun y : Pos => ‖y‖ / ε) (x := x) hP' hf
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hF : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x :=
      ((continuousAt_const.mul hP).smul
        ((continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id))
    refine hF.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set Pos)ᶜ from hx)] with y hy
    simp only [mem_compl_singleton_iff] at hy
    simp [coreForce, hy]

lemma thb_V_hasFDerivAt_zero {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    HasFDerivAt (thb_V ζ ε) (innerSL ℝ (-(coreForce ζ ε 0))) 0 := by
  have h0 : coreForce ζ ε 0 = 0 := by simp [coreForce]
  rw [h0, neg_zero, map_zero]
  have hs : (0 : ℝ) < 1 - sigmaStar := by linarith [thb_sigma_bounds.2]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hlt := (thb_bound_tendsto hε).eventually (gt_mem_nhds hc)
  have hball : Tendsto (fun y : Pos => ‖y‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm (E := Pos)).tendsto 0
  filter_upwards [hlt, hball.eventually (gt_mem_nhds (show (0 : ℝ) < 3 / 4 * ε by positivity))] with y hy1 hy2
  have hs0 : 0 ≤ ‖y‖ / ε := div_nonneg (norm_nonneg y) hε.le
  have hs34 : ‖y‖ / ε ≤ 3 / 4 := by
    rw [div_le_iff₀ hε]
    linarith
  have hV0 : thb_V ζ ε 0 = ε⁻¹ * ∫ r in Ioi (0 : ℝ), coreProfile ζ r := by
    simp [thb_V]
  have hsplit : thb_V ζ ε (0 + y) = ε⁻¹ * ((∫ r in Ioi (0 : ℝ), coreProfile ζ r) -
      ∫ r in (0 : ℝ)..(‖y‖ / ε), coreProfile ζ r) := by
    rw [zero_add]
    unfold thb_V
    rw [thb_tail_split hζ hs0]
  have hI0 : 0 ≤ ∫ r in (0 : ℝ)..(‖y‖ / ε), coreProfile ζ r := by
    rw [intervalIntegral.integral_of_le hs0]
    exact setIntegral_nonneg measurableSet_Ioc (fun r hr => thb_g_nonneg hζ hr.1)
  have hI : ∫ r in (0 : ℝ)..(‖y‖ / ε), coreProfile ζ r ≤ (‖y‖ / ε) * (‖y‖ / ε) ^ (1 - sigmaStar) := by
    rw [intervalIntegral.integral_of_le hs0]
    calc ∫ r in Ioc (0 : ℝ) (‖y‖ / ε), coreProfile ζ r
        ≤ ∫ r in Ioc (0 : ℝ) (‖y‖ / ε), (‖y‖ / ε) ^ (1 - sigmaStar) :=
          setIntegral_mono_on ((thb_g_integrableOn_Ioi0 hζ).mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by simp)) measurableSet_Ioc (fun r hr => by
              rw [thb_g_eq_rpow hζ hr.1 (le_trans hr.2 hs34)]
              exact Real.rpow_le_rpow hr.1.le hr.2 hs.le)
      _ = (‖y‖ / ε) * (‖y‖ / ε) ^ (1 - sigmaStar) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hs0, smul_eq_mul]
          ring
  have h0y : (0 : Pos →L[ℝ] ℝ) y = 0 := rfl
  have hdiff : thb_V ζ ε (0 + y) - thb_V ζ ε 0 - (0 : Pos →L[ℝ] ℝ) y =
      -(ε⁻¹ * ∫ r in (0 : ℝ)..(‖y‖ / ε), coreProfile ζ r) := by
    rw [hsplit, hV0, h0y]
    ring
  rw [hdiff, norm_neg, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hε.le) hI0)]
  calc ε⁻¹ * ∫ r in (0 : ℝ)..(‖y‖ / ε), coreProfile ζ r
      ≤ ε⁻¹ * ((‖y‖ / ε) * (‖y‖ / ε) ^ (1 - sigmaStar)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hε.le)
    _ = ‖y‖ * (ε⁻¹ * ε⁻¹ * (‖y‖ / ε) ^ (1 - sigmaStar)) := by ring
    _ ≤ ‖y‖ * c := mul_le_mul_of_nonneg_left hy1.le (norm_nonneg _)
    _ = c * ‖y‖ := mul_comm _ _

lemma thb_fderiv_eq {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    fderiv ℝ (thb_V ζ ε) x = innerSL ℝ (-(coreForce ζ ε x)) := by
  by_cases hx : x = 0
  · subst hx
    have h0 : coreForce ζ ε 0 = 0 := by simp [coreForce]
    rw [(thb_V_hasFDerivAt_zero hζ hε).fderiv, h0, neg_zero, map_zero]
  · exact (thb_V_hasFDerivAt hζ hε hx).fderiv

/-- The core potential is `C^1` on the whole space (its gradient `-coreForce` is continuous). -/
theorem thb_V_contDiff {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (thb_V ζ ε) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : x = 0
    · subst hx
      exact (thb_V_hasFDerivAt_zero hζ hε).differentiableAt
    · exact (thb_V_hasFDerivAt hζ hε hx).differentiableAt
  · have hfun : fderiv ℝ (thb_V ζ ε) = fun x => innerSL ℝ (-(coreForce ζ ε x)) :=
      funext (thb_fderiv_eq hζ hε)
    rw [hfun]
    exact (innerSL ℝ).continuous.comp (thb_coreForce_continuous hζ hε).neg

/-- Gradient form of the derivative: `HasGradientAt (thb_V zeta eps) (-coreForce zeta eps x) x` for `x != 0`. -/
lemma thb_V_hasGradientAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    HasGradientAt (thb_V ζ ε) (-(coreForce ζ ε x)) x :=
  (hasGradientAt_iff_hasFDerivAt).2 (thb_V_hasFDerivAt hζ hε hx)

end ChaosF
