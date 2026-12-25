module

public import ChaosF.Final.Proofs.WpoA

/-! # Job WPO, step W3 (first part): the core force is bounded for fixed `N` (`|K_eps(x)| <= 2 eps^-2`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ContDiff

/-- The core profile is bounded by `2` on `(0, infinity)`. -/
theorem wpo_coreProfile_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) :
    |coreProfile ζ r| ≤ 2 := by
  have hσ0 : (0 : ℝ) ≤ 1 - sigmaStar := by unfold sigmaStar eta; norm_num
  have hσ1 : 1 - sigmaStar ≤ 1 := by unfold sigmaStar eta; norm_num
  have ha0 : 0 ≤ r ^ (1 - sigmaStar) := Real.rpow_nonneg hr.le _
  have hb0 : 0 ≤ r ^ (-2 : ℝ) := Real.rpow_nonneg hr.le _
  have hζ01 := hζ.mem_Icc r hr.le
  unfold coreProfile
  rcases le_total r (3 / 4) with h1 | h1
  · rw [hζ.one_of_le r hr.le h1]
    have : r ^ (1 - sigmaStar) ≤ 1 :=
      Real.rpow_le_one hr.le (by linarith [hr, h1]) hσ0
    rw [abs_le]; constructor <;> nlinarith
  rcases le_total 1 r with h2 | h2
  · rw [hζ.zero_of_ge r h2]
    have : r ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by norm_num)
    rw [abs_le]; constructor <;> nlinarith
  · have hb : r ^ (-2 : ℝ) ≤ 2 := by
      rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have ha : r ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hr.le h2 hσ0
    have e1 : ζ r * r ^ (1 - sigmaStar) ≤ ζ r * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hζ01.1
    have e2 : (1 - ζ r) * r ^ (-2 : ℝ) ≤ (1 - ζ r) * 2 :=
      mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hζ01.2)
    have e3 : (0 : ℝ) ≤ ζ r * r ^ (1 - sigmaStar) := mul_nonneg hζ01.1 ha0
    have e4 : (0 : ℝ) ≤ (1 - ζ r) * r ^ (-2 : ℝ) := mul_nonneg (sub_nonneg.2 hζ01.2) hb0
    rw [abs_le]; constructor <;> linarith

/-- The core force is bounded by `2 eps^-2` for every `x`. -/
theorem wpo_coreForce_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 2 * ε ^ (-2 : ℝ) := by
  unfold coreForce
  split_ifs with hx
  · simp only [norm_zero]
    positivity
  · have hr : 0 < ‖x‖ / ε := div_pos (norm_pos_iff.2 hx) hε
    have hc : 0 ≤ ε ^ (-2 : ℝ) := Real.rpow_nonneg hε.le _
    have hxne : ‖x‖ ≠ 0 := (norm_pos_iff.2 hx).ne'
    rw [norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg hc, Real.norm_eq_abs, norm_inv, norm_norm,
      inv_mul_cancel₀ hxne, mul_one]
    have := wpo_coreProfile_bound hζ hr
    calc ε ^ (-2 : ℝ) * |coreProfile ζ (‖x‖ / ε)| ≤ ε ^ (-2 : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left this hc
      _ = 2 * ε ^ (-2 : ℝ) := by ring

end ChaosF.Proofs
