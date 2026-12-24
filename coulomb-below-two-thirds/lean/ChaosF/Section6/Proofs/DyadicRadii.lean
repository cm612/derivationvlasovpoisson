module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.S6

/-- Include the innermost ball and clip the last dyadic radius to the
outer cutoff. The clipped sequence is within a factor two of the
geometric sequence, and still covers every intermediate radius. -/
theorem dyadic_radii (ε ρ : ℝ) (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∃ k : ℕ, (k : ℝ) + 1 ≤ Real.logb 2 (ρ/ε) + 2 ∧
      (∀ j ≤ k, ε ≤ min ρ (ε * 2^j) ∧ ε * 2^j / 2 ≤ min ρ (ε * 2^j)) ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ ρ → ∃ j ≤ k,
        r ≤ min ρ (ε * 2^j) ∧ ε * 2^j ≤ 2 * max ε r) := by
  let l (r : ℝ) := Real.logb 2 (r / ε)
  let m (r : ℝ) := ⌈l r⌉₊
  have hlog (r : ℝ) (hr : ε ≤ r) : 0 ≤ l r := by
    change 0 ≤ Real.logb 2 (r / ε)
    apply (Real.le_logb_iff_rpow_le (by norm_num) (div_pos (hε.trans_le hr) hε)).2
    simpa using (le_div_iff₀ hε).2 (by simpa using hr)
  have hpow (r : ℝ) (hr : ε ≤ r) : r ≤ ε * 2^m r ∧ ε * 2^m r ≤ 2 * r := by
    have hp := div_pos (hε.trans_le hr) hε
    have h₁ := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).1
      (Nat.le_ceil (l r))
    rw [Real.rpow_natCast] at h₁
    have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (Nat.ceil_lt_add_one (hlog r hr)).le
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_one, show (2:ℝ) ^ l r = r / ε from Real.rpow_logb (by norm_num) (by norm_num) hp] at h₂
    constructor
    · simpa [mul_comm ε] using (div_le_iff₀ hε).1 h₁
    · have he : (2:ℝ)^m r ≤ (2*r)/ε := h₂.trans_eq (by ring)
      simpa [mul_comm ε] using (le_div_iff₀ hε).1 he
  refine ⟨m ρ, by linarith [Nat.ceil_lt_add_one (hlog ρ hερ)],?_,?_⟩
  · intro j hj
    have hg : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hmax : ε * (2:ℝ)^j ≤ 2*ρ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hε.le).trans (hpow ρ hερ).2
    exact ⟨le_min hερ (by nlinarith), le_min (by linarith) (by linarith [show 0 ≤ ε * (2:ℝ)^j by positivity])⟩
  · intro r _ hr
    refine ⟨m (max ε r), Nat.ceil_mono ?_, le_min hr (le_max_right ε r |>.trans
      (hpow (max ε r) (le_max_left ε r)).1), (hpow (max ε r) (le_max_left ε r)).2⟩
    exact Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (div_pos (hε.trans_le (le_max_left _ _)) hε)
      (div_le_div_of_nonneg_right (max_le hερ hr) hε.le)

end ChaosF.S6
