module

public import ChaosF.Section7.Proofs.SignedTwoBall

/-! # The two-time spatial estimate for independent impulse sources -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

private theorem arr_weighted_two_ball_scalar {r R Δ : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hΔ : 0 < Δ) :
    (min r R)^3 * (max r R)^3 * (max r R + Δ)^(-3:ℝ) ≤
      min (min (r^3) (R^3)) (r^3 * R^3 / Δ^3) := by
  let m := min r R
  let M := max r R
  have hm : 0 < m := lt_min hr hR
  have hM : 0 < M := hr.trans_le (le_max_left _ _)
  have hsum : 0 < M+Δ := add_pos hM hΔ
  have hprod : m^3*M^3 = r^3*R^3 := by
    rcases le_total r R with h | h
    · simp only [m,M,min_eq_left h,max_eq_right h]
    · simp only [m,M,min_eq_right h,max_eq_left h,mul_comm]
  change m^3 * M^3 * (M+Δ)^(-3:ℝ) ≤ _
  rw [show (-3:ℝ) = -(3:ℝ) by norm_num, Real.rpow_neg hsum.le,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
  have hnear : m^3*M^3/(M+Δ)^3 ≤ m^3 := by
    apply (div_le_iff₀ (pow_pos hsum 3)).mpr
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hM.le (le_add_of_nonneg_right hΔ.le) 3) (pow_nonneg hm.le 3)
  refine le_min (hnear.trans (le_min ?_ ?_)) ?_
  · exact pow_le_pow_left₀ hm.le (min_le_left _ _) 3
  · exact pow_le_pow_left₀ hm.le (min_le_right _ _) 3
  · rw [hprod]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hΔ 3)
      (pow_le_pow_left₀ hΔ.le (le_add_of_nonneg_left hM.le) 3)

theorem arr_weighted_two_ball {T pad Cf cf : ℝ} :
    ∃ B u₀ : ℝ, 0 ≤ B ∧ 0 < u₀ ∧
      ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase},
        ChaosData T pad Cf cf f → ReferenceFlow T pad f φ →
        ∀ a t s : ℝ, a ∈ paddedWindow T pad → t ∈ paddedWindow T pad →
          s ∈ paddedWindow T pad → 0 < s-t → s-t ≤ u₀ →
          ∀ x y : Pos, ∀ r R : ℝ, 0 < r → 0 < R →
          RepulsiveChaos.markLaw f a {z | ‖x - (φ t a z).1‖ ≤ r ∧ ‖y - (φ s a z).1‖ ≤ R} ≤
            ENNReal.ofReal (B * min (min (r ^ 3) (R ^ 3)) (r ^ 3 * R ^ 3 / (s - t) ^ 3)) := by
  let A := 8*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
  let B := max 0 A
  let u₀ := 1/(4*(1+|Cf|))
  have hB : 0 ≤ B := le_max_left _ _
  have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
  refine ⟨B,u₀,hB,hu₀,?_⟩
  intro f φ hf hφ a t s ha ht hs hΔ hle x y r R hr hR
  have hCf : 0 < Cf := hf.C_pos
  have hA : 0 ≤ A := by
    have hC := coarseMassK_nonneg Cf cf hCf.le
    dsimp [A]
    positivity
  have hlinear : (s-t)*(4*(1+|Cf|)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hle
  have habs : |Cf| = Cf := abs_of_pos hCf
  rw [habs] at hlinear
  have hprod : 0 ≤ Cf*(s-t) := mul_nonneg hCf.le hΔ.le
  have hΔ₁ : s-t ≤ 1 := by nlinarith
  have hsmall : Cf*(s-t)^2 ≤ 1/4 := calc
    _ = (Cf*(s-t))*(s-t) := by ring
    _ ≤ Cf*(s-t) := mul_le_of_le_one_right hprod hΔ₁
    _ ≤ _ := by nlinarith
  have hμ : RepulsiveChaos.markLaw f a ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw f a := by simp
  have hk := S7.signed_two_ball_kernel hf hφ ha ht hs (sub_nonneg.mp hΔ.le) hsmall
    (RepulsiveChaos.markLaw f a) 1 zero_le_one hμ x y r R hr hR
  simp only [norm_sub_rev (φ t a _).1 x, norm_sub_rev (φ s a _).1 y, mul_one] at hk
  refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ = A * ((min r R)^3 * (max r R)^3 * (max r R+(s-t))^(-3:ℝ)) := by unfold A; ring
    _ ≤ A * min (min (r^3) (R^3)) (r^3*R^3/(s-t)^3) :=
      mul_le_mul_of_nonneg_left (arr_weighted_two_ball_scalar hr hR hΔ) hA
    _ = _ := by rw [show B = A from max_eq_right hA]

end ChaosF.Proofs
