module

public import ChaosF.Section2.VirialDefs

/-! # Part F, Section 2: proof of `coreForce_le_softened` (node F-V1, hypothesis of `projected_virial`)

The bound `|K_eps(x)| <= 8/(eps+|x|)^2` for the core force of `eq:core`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

lemma vr_one_sub_sigmaStar_mem : (0 : ℝ) ≤ 1 - sigmaStar ∧ 1 - sigmaStar ≤ 1 := by
  simp only [sigmaStar, eta]
  norm_num

/-- On `[0,1]` the core profile is bounded by `2`. -/
lemma vr_coreProfile_le_two {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1) :
    |coreProfile ζ u| ≤ 2 := by
  obtain ⟨hp0, hp1⟩ := vr_one_sub_sigmaStar_mem
  have ha0 : 0 ≤ u ^ (1 - sigmaStar) := Real.rpow_nonneg hu0 _
  have ha1 : u ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hu0 hu hp0
  have hz := hζ.mem_Icc u hu0
  unfold coreProfile
  by_cases h34 : u ≤ 3 / 4
  · rw [hζ.one_of_le u hu0 h34]
    rw [abs_le]
    constructor <;> nlinarith
  · rw [not_le] at h34
    have hb : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
      rw [Real.rpow_neg hu0, Real.rpow_two]
    have hb0 : 0 ≤ u ^ (-2 : ℝ) := Real.rpow_nonneg hu0 _
    have hb2 : u ^ (-2 : ℝ) ≤ 2 := by
      rw [hb, inv_eq_one_div, div_le_iff₀ (by nlinarith)]
      nlinarith
    have hz0 := hz.1
    have hz1 := hz.2
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hz0 ha0, mul_nonneg (sub_nonneg.mpr hz1) hb0]
    · nlinarith [mul_nonneg hz0 ha0, mul_nonneg (sub_nonneg.mpr hz1) hb0,
        mul_nonneg hz0 (sub_nonneg.mpr ha1), mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hb2)]

/-- For `u >= 1` the core profile is `u^(-2)`. -/
lemma vr_coreProfile_ge_one {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {u : ℝ} (hu : 1 ≤ u) :
    |coreProfile ζ u| ≤ 8 / (1 + u) ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hz : ζ u = 0 := hζ.zero_of_ge u hu
  have hb : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg hu0.le, Real.rpow_two]
  unfold coreProfile
  simp only [hz, hb, zero_mul, zero_add, sub_zero, one_mul]
  rw [abs_of_pos (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The core profile is bounded by `8/(1+u)^2` on `[0, infinity)`. -/
lemma vr_coreProfile_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {u : ℝ} (hu0 : 0 ≤ u) :
    |coreProfile ζ u| ≤ 8 / (1 + u) ^ 2 := by
  by_cases hu : u ≤ 1
  · refine (vr_coreProfile_le_two hζ hu0 hu).trans ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [not_le] at hu
    exact vr_coreProfile_ge_one hζ hu.le

/-- **`coreForce_le_softened`**: `|K_eps(x)| <= 8/(eps+|x|)^2`. -/
theorem coreForce_le_softened_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 8 / (ε + ‖x‖) ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp only [coreForce, if_true, norm_zero, add_zero]
    positivity
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
    have hpow : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε _
    have hpow' : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
      rw [Real.rpow_neg hε.le, Real.rpow_two]
    unfold coreForce
    rw [if_neg hx, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hpow, hpow']
    have hcp := vr_coreProfile_le hζ (u := ‖x‖ / ε) (by positivity)
    have heq : (ε ^ 2)⁻¹ * (8 / (1 + ‖x‖ / ε) ^ 2) = 8 / (ε + ‖x‖) ^ 2 := by
      field_simp
    calc (ε ^ 2)⁻¹ * |coreProfile ζ (‖x‖ / ε)|
        ≤ (ε ^ 2)⁻¹ * (8 / (1 + ‖x‖ / ε) ^ 2) :=
          mul_le_mul_of_nonneg_left hcp (by positivity)
      _ = 8 / (ε + ‖x‖) ^ 2 := heq

end ChaosF.Proofs
