module

public import VPFPChaos.Tracking.R1.Basic
public import VPFPChaos.Tracking.A2.RieszIdent
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Block R1: Coulomb convolution bounds

Elementary pointwise bounds for the single-mollifier Coulomb convolution
`trkR1ConvK φ a`, used later in the comparison of the empirical force with the
smoothed empirical measure.  All estimates are uniform in the spatial variable.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2

/-- Translating the density in the single-mollifier convolution evaluates the
untranslated convolution at the translated point. -/
lemma trkR1_convK_shift (φ : Pos → ℝ) (a : ℝ) (c x : Pos) :
    trkR1ConvK φ a (x - c) =
      trkA1_convK (fun y => trkA1_phiA φ a (y - c)) x := by
  rw [trkR1_convK_eq_A1_convK, trkA1_convK_translate]

/-- The single-mollifier Coulomb convolution vanishes at the origin. -/
lemma trkR1_convK_zero {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a) :
    trkR1ConvK φ a 0 = 0 := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  rw [trkR1_convK_eq_A1_convK]
  exact trkA1_convK_zero (trkA1_phiA_radial hA1 ha)

/-- A uniform pointwise bound for the single-mollifier Coulomb convolution. -/
lemma trkR1_convK_norm_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → ∀ x : Pos,
      ‖trkR1ConvK φ a x‖ ≤ C * a⁻¹ ^ 2 := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  obtain ⟨B, hBpos, hB⟩ := trkR1_mollifier_bound hφ
  let C : ℝ := 9 * Real.pi * B
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (by positivity) hBpos
  refine ⟨C, hCpos, ?_⟩
  intro a ha x
  have hInt : Integrable (fun y : Pos => trkA1_phiA φ a y • kC (x - y)) volume :=
    trkA1_integrable_convK (trkA1_phiA_continuous hA1 a)
      (trkA1_phiA_hasCompactSupport hA1 ha) x
  have hNormInt : Integrable (fun y : Pos => trkA1_phiA φ a y * ‖kC (x - y)‖) volume := by
    refine hInt.norm.congr (Filter.Eventually.of_forall fun y => ?_)
    change ‖trkA1_phiA φ a y • kC (x - y)‖ =
      trkA1_phiA φ a y * ‖kC (x - y)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trkA1_phiA_nonneg hA1 ha y)]
  let S : Set Pos := Metric.ball (0 : Pos) (3 * a / 4)
  have hSmeas : MeasurableSet S := measurableSet_ball
  have hzero_out : ∀ y : Pos, y ∉ S → trkA1_phiA φ a y * ‖kC (x - y)‖ = 0 := by
    intro y hy
    have hphi0 : trkA1_phiA φ a y = 0 := by
      by_contra hne
      have hle : ‖y‖ ≤ a / 2 := trkA1_phiA_support hA1 ha hne
      have hmem : y ∈ S := by
        simp [S, Metric.mem_ball, dist_eq_norm]
        linarith
      exact hy hmem
    simp [hphi0]
  have hIntSet : IntegrableOn (fun y : Pos => trkA1_phiA φ a y * ‖kC (x - y)‖) S volume := by
    refine hNormInt.integrableOn
  have hkCIntS : IntegrableOn (fun y : Pos => ‖kC (x - y)‖) S volume :=
    trkA2_integrableOn_kC_ball (a := 3 * a / 4) (by positivity) x
  have hphiBound : ∀ y : Pos, trkA1_phiA φ a y ≤ B * (a ^ 3)⁻¹ := by
    intro y
    unfold trkA1_phiA
    have hpow : 0 ≤ (a ^ 3)⁻¹ := by positivity
    have hy : φ (a⁻¹ • y) ≤ B := hB _
    calc (a ^ 3)⁻¹ * φ (a⁻¹ • y) ≤ (a ^ 3)⁻¹ * B :=
          mul_le_mul_of_nonneg_left hy hpow
      _ = B * (a ^ 3)⁻¹ := by ring
  have hstep1 :
      ‖trkA1_convK (trkA1_phiA φ a) x‖ ≤
        ∫ y : Pos, trkA1_phiA φ a y * ‖kC (x - y)‖ := by
    calc ‖∫ y : Pos, trkA1_phiA φ a y • kC (x - y)‖
        ≤ ∫ y : Pos, ‖trkA1_phiA φ a y • kC (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y : Pos, trkA1_phiA φ a y * ‖kC (x - y)‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          change ‖trkA1_phiA φ a y • kC (x - y)‖ =
            trkA1_phiA φ a y * ‖kC (x - y)‖
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (trkA1_phiA_nonneg hA1 ha y)]
  have hfull_eq_set :
      (∫ y : Pos, trkA1_phiA φ a y * ‖kC (x - y)‖) =
        ∫ y : Pos in S, trkA1_phiA φ a y * ‖kC (x - y)‖ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out).symm
  have hdom_bound :
      (∫ y : Pos in S, trkA1_phiA φ a y * ‖kC (x - y)‖) ≤
        ∫ y : Pos in S, (B * (a ^ 3)⁻¹) * ‖kC (x - y)‖ := by
    refine setIntegral_mono_on hIntSet (hkCIntS.const_mul (B * (a ^ 3)⁻¹)) hSmeas ?_
    · intro y hy
      exact mul_le_mul_of_nonneg_right (hphiBound y) (norm_nonneg _)
  have hfactor :
      (∫ y : Pos in S, (B * (a ^ 3)⁻¹) * ‖kC (x - y)‖) =
        (B * (a ^ 3)⁻¹) * ∫ y : Pos in S, ‖kC (x - y)‖ := by
    change (∫ y : Pos, (B * (a ^ 3)⁻¹) * ‖kC (x - y)‖ ∂(volume.restrict S)) =
      (B * (a ^ 3)⁻¹) * ∫ y : Pos, ‖kC (x - y)‖ ∂(volume.restrict S)
    rw [integral_const_mul]
  have hkey : (∫ y : Pos in S, ‖kC (x - y)‖) ≤ 9 * Real.pi * a := by
    by_cases hx : ‖x‖ < a
    · have hsub : S ⊆ Metric.ball x (2 * a) := by
        intro y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
        have hy_norm : ‖y‖ < 3 * a / 4 := by simpa [S, Metric.mem_ball, dist_eq_norm] using hy
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
          _ < 3 * a / 4 + a := by linarith
          _ < 2 * a := by linarith
      have hswap : (fun y : Pos => ‖kC (x - y)‖) = (fun y : Pos => ‖kC (y - x)‖) := by
        funext y
        rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]
      have hint_ball : IntegrableOn (fun y : Pos => ‖kC (x - y)‖)
          (Metric.ball x (2 * a)) volume := by
        rw [hswap]
        exact trkA2_integrableOn_kC_ball_center (2 * a) (by positivity) x
      have hnonneg : ∀ᵐ y ∂(volume.restrict (Metric.ball x (2 * a))),
          0 ≤ ‖kC (x - y)‖ := Filter.Eventually.of_forall fun y => norm_nonneg _
      have hmono := setIntegral_mono_set hint_ball hnonneg
        (Filter.Eventually.of_forall fun y hy => hsub hy)
      calc (∫ y : Pos in S, ‖kC (x - y)‖)
          ≤ ∫ y : Pos in Metric.ball x (2 * a), ‖kC (x - y)‖ := hmono
        _ = ∫ y : Pos in Metric.ball x (2 * a), ‖kC (y - x)‖ := by rw [hswap]
        _ = 4 * Real.pi * (2 * a) := trkA2_integral_kC_ball_center (2 * a) (by positivity) x
        _ = 8 * Real.pi * a := by ring
        _ ≤ 9 * Real.pi * a := by
            have hpi : 0 ≤ Real.pi := Real.pi_pos.le
            nlinarith
    · have hxge : a ≤ ‖x‖ := le_of_not_gt hx
      have hbound : ∀ y : Pos, y ∈ S → ‖kC (x - y)‖ ≤ 16 * (a ^ 2)⁻¹ := by
        intro y hy
        have hy_norm : ‖y‖ < 3 * a / 4 := by simpa [S, Metric.mem_ball, dist_eq_norm] using hy
        have hdist : a / 4 ≤ ‖x - y‖ := by
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by
            have := norm_sub_le x y
            linarith [norm_sub_norm_le x y]
          linarith
        have hposdist : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hdist
        rw [trkA2_kC_norm]
        have hsquare : (a / 4) ^ 2 ≤ ‖x - y‖ ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) hdist 2
        calc ‖x - y‖ ^ (-(2 : ℝ)) = ((‖x - y‖ ^ 2))⁻¹ := by
              rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
          _ ≤ (((a / 4) ^ 2))⁻¹ := by
              exact inv_anti₀ (by positivity) hsquare
          _ = 16 * (a ^ 2)⁻¹ := by
              field_simp [ha.ne']
              ring
      have hconstInt : IntegrableOn (fun y : Pos => (16 * (a ^ 2)⁻¹ : ℝ)) S volume :=
        integrableOn_const (by finiteness)
      have hmono : (∫ y : Pos in S, ‖kC (x - y)‖) ≤
          ∫ y : Pos in S, (16 * (a ^ 2)⁻¹ : ℝ) := by
        refine setIntegral_mono_on hkCIntS hconstInt hSmeas hbound
      have hvol_set : volume.real S = (3 * a / 4) ^ 3 * (Real.pi * 4 / 3) := by
        have hv := EuclideanSpace.volume_ball_fin_three (0 : Pos) (3 * a / 4)
        have hfin : volume S ≠ ⊤ := by
          rw [show S = Metric.ball (0 : Pos) (3 * a / 4) from rfl, hv]
          finiteness
        rw [Measure.real, show S = Metric.ball (0 : Pos) (3 * a / 4) from rfl, hv]
        rw [ENNReal.toReal_mul]
        have h1 : (ENNReal.ofReal (3 * a / 4) ^ 3).toReal = (3 * a / 4) ^ 3 := by
          rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
        have h2 : (ENNReal.ofReal (Real.pi * 4 / 3)).toReal = Real.pi * 4 / 3 :=
          ENNReal.toReal_ofReal (by positivity)
        rw [h1, h2]
      have hconstVal : (∫ y : Pos in S, (16 * (a ^ 2)⁻¹ : ℝ)) =
          volume.real S * (16 * (a ^ 2)⁻¹) := by
        rw [setIntegral_const]
        simp [smul_eq_mul]
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hcalc : (3 * a / 4) ^ 3 * (Real.pi * 4 / 3) * (16 * (a ^ 2)⁻¹) =
          9 * Real.pi * a := by
        field_simp [ha.ne']
        ring
      calc (∫ y : Pos in S, ‖kC (x - y)‖)
          ≤ ∫ y : Pos in S, (16 * (a ^ 2)⁻¹ : ℝ) := hmono
        _ = volume.real S * (16 * (a ^ 2)⁻¹) := hconstVal
        _ = 9 * Real.pi * a := by rw [hvol_set, hcalc]
  calc ‖trkR1ConvK φ a x‖ = ‖trkA1_convK (trkA1_phiA φ a) x‖ := by
        rw [trkR1_convK_eq_A1_convK]
    _ ≤ ∫ y : Pos, trkA1_phiA φ a y * ‖kC (x - y)‖ := hstep1
    _ = ∫ y : Pos in S, trkA1_phiA φ a y * ‖kC (x - y)‖ := hfull_eq_set
    _ ≤ (B * (a ^ 3)⁻¹) * ∫ y : Pos in S, ‖kC (x - y)‖ := by
        rw [← hfactor]
        exact hdom_bound
    _ ≤ (B * (a ^ 3)⁻¹) * (9 * Real.pi * a) := by
        exact mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (9 * Real.pi * B) * a⁻¹ ^ 2 := by
        field_simp [ha.ne']

end VPFPChaos.Tracking.R1

end
