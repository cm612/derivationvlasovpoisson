module

public import ChaosF.Barrier.Force

/-! # Section 13, B2(a): bounds on the barrier force (`barrierForce`)

(a1) `|K(x)| ≤ 2|x|^{-2}` for all `x` and `ε ≥ 0`; (a2) `K = Coulomb` for `|x| ≥ ε > 0`;
(a3) `|K(x)| ≤ ε^{-2}(|x|/ε)^{1-σ}` for `|x| ≤ 3ε/4`.
-/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- `y^{-2} = (y^2)⁻¹` for real `y > 0`. -/
theorem bd_rpow_m2 {y : ℝ} (hy : 0 < y) : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
  rw [Real.rpow_neg hy.le, Real.rpow_two]

/-- A unit direction scaled by `c`. -/
theorem bd_smul_unit (c : ℝ) {x : Pos} (hx : x ≠ 0) :
    ‖c • (‖x‖⁻¹ • x)‖ = |c| := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  field_simp

/-- The Coulomb kernel as a scalar times the unit direction. -/
theorem bd_coulomb_eq (x : Pos) : CoulombCutoff.coulombKernel 1 x = (‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • x) := by
  unfold CoulombCutoff.coulombKernel
  rw [smul_smul]
  congr 1
  ring

/-- The profile lies in `[0, 2 s^{-2}]` for `s > 0`. -/
theorem bd_profile_bound {σ : ℝ} (hσ' : σ < 1) {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {s : ℝ} (hs : 0 < s) :
    0 ≤ barrierProfile σ ζ s ∧ barrierProfile σ ζ s ≤ 2 * (s ^ 2)⁻¹ := by
  have hz := hζ.mem_Icc s hs.le
  have h0 : 0 ≤ s ^ (1 - σ) := Real.rpow_nonneg hs.le _
  have hinv : 0 ≤ (s ^ 2)⁻¹ := by positivity
  unfold barrierProfile
  rw [bd_rpow_m2 hs]
  constructor
  · have h1 : 0 ≤ ζ s * s ^ (1 - σ) := mul_nonneg hz.1 h0
    have h2 : 0 ≤ (1 - ζ s) * (s ^ 2)⁻¹ := mul_nonneg (by linarith [hz.2]) hinv
    linarith
  · by_cases hs1 : s ≤ 1
    · have hA : s ^ (1 - σ) ≤ 1 := Real.rpow_le_one hs.le hs1 (by linarith)
      have hB : 1 ≤ (s ^ 2)⁻¹ := by
        rw [le_inv_comm₀ one_pos (by positivity)]
        nlinarith
      have h1 : ζ s * s ^ (1 - σ) ≤ (s ^ 2)⁻¹ := by
        nlinarith [hz.1, hz.2]
      have h2 : (1 - ζ s) * (s ^ 2)⁻¹ ≤ (s ^ 2)⁻¹ := by
        nlinarith [hz.1, hz.2]
      linarith
    · have hz0 : ζ s = 0 := hζ.zero_of_ge s (by linarith [not_le.mp hs1])
      rw [hz0]
      have : (1 : ℝ) - 0 = 1 := by ring
      rw [this, zero_mul, zero_add, one_mul]
      linarith

/-- The force at a nonzero point, `ε > 0`. -/
theorem bd_barrier_pos {σ : ℝ} {ζ : ℝ → ℝ} {ε : ℝ} {x : Pos} (hε : 0 < ε) (hx : x ≠ 0) :
    barrierForce σ ζ ε x = (ε ^ (-2 : ℝ) * barrierProfile σ ζ (‖x‖ / ε)) • (‖x‖⁻¹ • x) := by
  unfold barrierForce
  rw [if_neg hε.ne', if_neg hx]

/-- (a1) `|K(x)| ≤ 2|x|^{-2}` for every `x` and every `ε ≥ 0`. -/
theorem bd_norm_le {σ : ℝ} (hσ' : σ < 1) {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 ≤ ε) (x : Pos) :
    ‖barrierForce σ ζ ε x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹ := by
  rcases hε.eq_or_lt with h0 | hpos
  · rw [← h0, barrierForce_zero]
    by_cases hx : x = 0
    · subst hx
      simp [CoulombCutoff.coulombKernel]
    · rw [bd_coulomb_eq, bd_smul_unit _ hx, abs_of_nonneg (by positivity)]
      have : (0 : ℝ) ≤ (‖x‖ ^ 2)⁻¹ := by positivity
      linarith
  · by_cases hx : x = 0
    · subst hx
      unfold barrierForce
      rw [if_neg hpos.ne', if_pos rfl]
      simp
    · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [bd_barrier_pos hpos hx, bd_smul_unit _ hx]
      obtain ⟨h1, h2⟩ := bd_profile_bound hσ' hζ (s := ‖x‖ / ε) (div_pos hr hpos)
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _) h1), bd_rpow_m2 hpos]
      calc (ε ^ 2)⁻¹ * barrierProfile σ ζ (‖x‖ / ε)
          ≤ (ε ^ 2)⁻¹ * (2 * ((‖x‖ / ε) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * (‖x‖ ^ 2)⁻¹ := by
          field_simp

/-- (a2) For `0 < ε ≤ |x|` the barrier force is the Coulomb kernel. -/
theorem bd_coulomb_of_far {σ : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {x : Pos} (hle : ε ≤ ‖x‖) :
    barrierForce σ ζ ε x = CoulombCutoff.coulombKernel 1 x := by
  have hx : x ≠ 0 := by
    intro h
    subst h
    simp at hle
    linarith
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hz0 : ζ (‖x‖ / ε) = 0 := hζ.zero_of_ge _ ((one_le_div hε).mpr hle)
  rw [bd_barrier_pos hε hx, bd_coulomb_eq]
  congr 1
  unfold barrierProfile
  rw [hz0, bd_rpow_m2 (div_pos hr hε), bd_rpow_m2 hε]
  simp only [zero_mul, zero_add, sub_zero, one_mul]
  field_simp

/-- (a3) `|K(x)| ≤ ε^{-2}(|x|/ε)^{1-σ}` for `|x| ≤ 3ε/4`. -/
theorem bd_cut_bound {σ : ℝ} (hσ' : σ < 1) {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos)
    (hx : ‖x‖ ≤ 3 / 4 * ε) :
    ‖barrierForce σ ζ ε x‖ ≤ ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - σ) := by
  have hpow : (0 : ℝ) ≤ ε ^ (-2 : ℝ) := Real.rpow_nonneg hε.le _
  by_cases h0 : x = 0
  · subst h0
    unfold barrierForce
    rw [if_neg hε.ne', if_pos rfl]
    have hz : (0 : ℝ) ^ (1 - σ) = 0 := Real.zero_rpow (by linarith : (0 : ℝ) < 1 - σ).ne'
    simp [hz]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr h0
    have hs : ‖x‖ / ε ≤ 3 / 4 := (div_le_iff₀ hε).mpr hx
    have hz1 : ζ (‖x‖ / ε) = 1 := hζ.one_of_le _ (div_pos hr hε).le hs
    rw [bd_barrier_pos hε h0, bd_smul_unit _ h0]
    unfold barrierProfile
    rw [hz1]
    simp only [sub_self, zero_mul, add_zero, one_mul]
    rw [abs_of_nonneg (mul_nonneg hpow (Real.rpow_nonneg (div_pos hr hε).le _))]
