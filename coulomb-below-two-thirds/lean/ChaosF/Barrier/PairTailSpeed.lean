module

public import ChaosF.MathlibImports

/-! # Section 13, B5 (pair tail): the speed of a pair at time `τ = cs · r · √(c₂/P)`, `r = c₂/(NP)`, `c₂ = t²`.

`pt_speed`: `cc (2/N) τ/ℓ² ≥ (9/2) cc cs √P / t` whenever `r ≤ d ≤ 2r` and `ℓ = d/3`. Helpers prefixed `pt_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

theorem pt_speed (cc cs t N P d : ℝ) (hcc : 0 < cc) (hcs : 0 < cs) (ht : 0 < t) (hN : 0 < N) (hP : 0 < P)
    (hd : t ^ 2 / (N * P) ≤ d) (hd2 : d ≤ 2 * (t ^ 2 / (N * P))) :
    (9 / 2) * cc * cs / t * Real.sqrt P ≤
      cc * (2 * 1 / N) * (cs * (t ^ 2 / (N * P)) * Real.sqrt (t ^ 2 / P)) / (d / 3) ^ 2 := by
  set r := t ^ 2 / (N * P) with hr_def
  have hr : 0 < r := by positivity
  have hdpos : 0 < d := lt_of_lt_of_le hr hd
  have hq0 : 0 < (d / 3) ^ 2 := by positivity
  have hq : (d / 3) ^ 2 ≤ 4 * r ^ 2 / 9 := by nlinarith
  set A0 := cc * (2 * 1 / N) * (cs * r * Real.sqrt (t ^ 2 / P)) with hA0
  have hA0nn : 0 ≤ A0 := by
    have : 0 ≤ Real.sqrt (t ^ 2 / P) := Real.sqrt_nonneg _
    positivity
  have h1 : A0 / (4 * r ^ 2 / 9) ≤ A0 / (d / 3) ^ 2 := div_le_div_of_nonneg_left hA0nn hq0 hq
  have hsqrt : Real.sqrt (t ^ 2 / P) = t / Real.sqrt P := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hsP2 : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP.le
  have heq : A0 / (4 * r ^ 2 / 9) = (9 / 2) * cc * cs / t * Real.sqrt P := by
    rw [hA0, hsqrt, div_eq_iff (by positivity), hr_def]
    field_simp
    rw [hsP2]
    ring
  rw [← heq]
  exact h1
