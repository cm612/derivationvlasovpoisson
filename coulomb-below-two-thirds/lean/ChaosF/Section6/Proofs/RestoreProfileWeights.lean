module

public import ChaosF.Section6.Proofs.RestoreProfiles

@[expose] public section
namespace ChaosF.S6

open Set
open scoped NNReal

theorem restore_scaled_profile_bound {χ : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L χ)
    (D x y : ℝ) (hD : 0 < D) :
    |χ (x/D)-χ (y/D)| ≤ (L:ℝ)* |x-y|/D := by
  have hh := hL.dist_le_mul (x/D) (y/D)
  rw [Real.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos hD] at hh
  exact hh.trans_eq (by ring)

theorem restore_position_cutoff_weight {χ : ℝ → ℝ} {L : ℝ≥0}
    (hχ : RepulsiveChaos.RadialCutoff χ) (hL : LipschitzWith L χ)
    (R D r x y : ℝ) (hR : 0 < R) (hRD : R ≤ D) (hr : 0 ≤ r)
    (hx : |x-r| ≤ 4*R) (hy : |y-r| ≤ 4*R) :
    |χ (x/D)-χ (y/D)| *(R+r) ≤ 56*(L:ℝ)*R := by
  have hD := hR.trans_le hRD
  by_cases h : 2*D ≤ x ∧ 2*D ≤ y
  · rw [hχ.outer _ ((le_div_iff₀ hD).mpr h.1),hχ.outer _ ((le_div_iff₀ hD).mpr h.2),sub_self,abs_zero,zero_mul]
    positivity
  have hscale : R+r ≤ 7*D := by
    by_cases h₁ : 2*D ≤ x
    · have h₂ : y < 2*D := lt_of_not_ge fun h₂ => h ⟨h₁,h₂⟩
      linarith [(abs_le.mp hy).1]
    · linarith [(abs_le.mp hx).1,lt_of_not_ge h₁]
  have hxy : |x-y| ≤ 8*R := by
    have hh := abs_sub_le x r y
    rw [abs_sub_comm r y] at hh
    linarith
  calc
    _ ≤ ((L:ℝ)* |x-y|/D)*(R+r) := mul_le_mul_of_nonneg_right
      (restore_scaled_profile_bound hL D x y hD) (by positivity)
    _ ≤ ((L:ℝ)*(8*R)/D)*(7*D) := by gcongr
    _ = _ := by field_simp <;> ring

theorem restore_velocity_cutoff_weight {χ : ℝ → ℝ} {L : ℝ≥0}
    (hχ : RepulsiveChaos.RadialCutoff χ) (hL : LipschitzWith L χ)
    (R D V r y v w : ℝ) (hR : 0 < R) (hRD : R ≤ D) (hDV : D ≤ V) (hr : 0 ≤ r)
    (hy : |y-r| ≤ 4*R) (hv : |v-w| ≤ 8*R) :
    (χ (y/D)* |χ (v/V)-χ (w/V)|)*(R+r) ≤ 56*(L:ℝ)*R := by
  have hD := hR.trans_le hRD
  have hV := hD.trans_le hDV
  by_cases h : 2*D ≤ y
  · rw [hχ.outer _ ((le_div_iff₀ hD).mpr h),zero_mul,zero_mul]
    positivity
  have hscale : R+r ≤ 7*V := by linarith [(abs_le.mp hy).1,lt_of_not_ge h]
  calc
    _ ≤ |χ (v/V)-χ (w/V)| *(R+r) := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (hχ.range _).2) (by positivity)
    _ ≤ ((L:ℝ)* |v-w|/V)*(R+r) := mul_le_mul_of_nonneg_right
      (restore_scaled_profile_bound hL V v w hV) (by positivity)
    _ ≤ ((L:ℝ)*(8*R)/V)*(7*V) := by gcongr
    _ = _ := by field_simp <;> ring

end ChaosF.S6
