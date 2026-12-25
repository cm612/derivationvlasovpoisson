module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.S7

/-- In the ball of radius (3l) the first-derivative envelope can be
paid by the more singular envelope, with a factor (l/z).
This is the near-origin part of the derivative translation bound. -/
theorem signed_incr_restore_near_power (σ z l r : ℝ)
    (hσ : 0 ≤ σ) (hz : 0 < z) (hl : 0 < l) (hr : 0 < r) (hrl : r ≤ 3*l) :
    1+(z/r)^σ ≤ 6*(l/z)*(1+(z/r)^(1+σ)) := by
  let t := z/r
  have ht : 0 < t := div_pos hz hr
  have hT : t ≤ 1+t^(1+σ) := by
    by_cases h : t ≤ 1
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
    · exact ((Real.rpow_one t).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith))).trans
          (le_add_of_nonneg_left zero_le_one)
  have hW : t^(1+σ) = t*t^σ := by rw [Real.rpow_add ht,Real.rpow_one]
  have hp : 1 ≤ (3*(l/z))*t := by
    change 1 ≤ 3*(l/z)*(z/r)
    rw [show 3*(l/z)*(z/r)=3*l/r by field_simp]
    exact (one_le_div hr).2 hrl
  calc
    _ ≤ (3*(l/z)*t)*(1+t^σ) :=
      le_mul_of_one_le_left (by positivity) hp
    _ = (3*(l/z))*(t+t^(1+σ)) := by rw [hW]; ring
    _ ≤ (3*(l/z))*(2*(1+t^(1+σ))) := by
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hT, Real.rpow_nonneg ht.le (1+σ)]
    _ = _ := by ring

/-- Moving to a point whose radius is at least half of the reference
radius costs a fixed power of two in the more singular envelope. -/
theorem signed_incr_restore_away_power (σ z r s : ℝ)
    (hσ : 0 ≤ σ) (hz : 0 < z) (hr : 0 < r) (hs : r/2 ≤ s) :
    1+(z/s)^(1+σ) ≤ 2^(1+σ)*(1+(z/r)^(1+σ)) := by
  have hs' : 0 < s := lt_of_lt_of_le (by positivity : 0 < r/2) hs
  have ht : z/s ≤ 2*(z/r) := by
    calc
      _ ≤ z/(r/2) := div_le_div_of_nonneg_left hz.le (by positivity) hs
      _ = _ := by ring
  have hpow := Real.rpow_le_rpow (div_nonneg hz.le hs'.le) ht (by linarith : 0 ≤ 1+σ)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (div_nonneg hz.le hr.le)] at hpow
  have h₂ : 1 ≤ (2:ℝ)^(1+σ) := Real.one_le_rpow (by norm_num) (by linarith)
  nlinarith only [hpow,h₂]

end ChaosF.S7
