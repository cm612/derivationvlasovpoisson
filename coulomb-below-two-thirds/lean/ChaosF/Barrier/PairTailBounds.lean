module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.PairTailSpeed

/-! # Section 13, B5 (pair tail): real estimates for the pair scales.

With `r = t²/(NP)`, `τ = cs r √(t²/P)`, `u = N^{-1/3}`, `R = u²`, `Rh = u`, `Cτ = cs t³`.  Helpers prefixed `pt_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

/-- `τ² (2/N) ≤ cd² (d/3)³` when `cs² = cd²/54` and `r ≤ d`. -/
theorem pt_tau_sq (cd cs t N P d : ℝ) (hcs2 : cs ^ 2 = cd ^ 2 / 54) (ht : 0 < t) (hN : 0 < N) (hP : 0 < P)
    (hd : t ^ 2 / (N * P) ≤ d) (hr0 : 0 ≤ t ^ 2 / (N * P)) :
    (cs * (t ^ 2 / (N * P)) * Real.sqrt (t ^ 2 / P)) ^ 2 * (2 * 1 / N) ≤ cd ^ 2 * (d / 3) ^ 3 := by
  set r := t ^ 2 / (N * P) with hr
  have hsq : Real.sqrt (t ^ 2 / P) ^ 2 = t ^ 2 / P := Real.sq_sqrt (by positivity)
  have hid : t ^ 2 / P * (2 * 1 / N) = 2 * r := by
    rw [hr]; field_simp
  have hlhs : (cs * r * Real.sqrt (t ^ 2 / P)) ^ 2 * (2 * 1 / N) = 2 * cs ^ 2 * r ^ 2 * r := by
    have : (cs * r * Real.sqrt (t ^ 2 / P)) ^ 2 * (2 * 1 / N) =
        cs ^ 2 * r ^ 2 * (Real.sqrt (t ^ 2 / P) ^ 2 * (2 * 1 / N)) := by ring
    rw [this, hsq, show t ^ 2 / P * (2 * 1 / N) = 2 * r from hid]
    ring
  rw [hlhs, hcs2]
  have hr3 : r ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ hr0 hd 3
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  nlinarith [mul_le_mul_of_nonneg_left hr3 (sq_nonneg cd)]

/-- The cutoff of the pair time: `τ ≤ Cτ / N` with `Cτ = cs t³`. -/
theorem pt_tau_le (cs t N P : ℝ) (hcs : 0 < cs) (ht : 0 < t) (hN : 0 < N) (hP : 1 ≤ P) :
    cs * (t ^ 2 / (N * P)) * Real.sqrt (t ^ 2 / P) ≤ cs * t ^ 3 * (1 / N) := by
  have hs : Real.sqrt (t ^ 2 / P) ≤ t := by
    rw [Real.sqrt_le_left ht.le]
    have hP0 : 0 < P := by linarith
    rw [div_le_iff₀ hP0]
    nlinarith [sq_nonneg t]
  have hr : t ^ 2 / (N * P) ≤ t ^ 2 * (1 / N) := by
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h0 : 0 ≤ t ^ 2 / (N * P) := by positivity
  calc cs * (t ^ 2 / (N * P)) * Real.sqrt (t ^ 2 / P) ≤ cs * (t ^ 2 * (1 / N)) * t := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hr hcs.le) hs (Real.sqrt_nonneg _) (by positivity)
    _ = cs * t ^ 3 * (1 / N) := by ring

/-- The two dynamical bounds at the scale `u = N^{-1/3}`: `G = 1/u² + 8u ≤ 9/u²`. -/
theorem pt_tauG (τ Cτ κ Cd u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1 / 2) (hτ : 0 ≤ τ) (hτC : τ ≤ Cτ * u ^ 3)
    (hκ : 9 * Cτ ^ 2 * u ^ 2 ≤ κ) (hCd : 0 ≤ Cd) (h9 : 9 * Cd * Cτ * u ≤ 1) :
    τ ^ 2 * (1 / u ^ 2 + 8 * u) ≤ κ * u ^ 2 ∧ Cd * τ * (1 / u ^ 2 + 8 * u) ≤ 1 := by
  have hG : 1 / u ^ 2 + 8 * u ≤ 9 / u ^ 2 := by
    have hu2 : 0 < u ^ 2 := by positivity
    rw [div_add' _ _ _ hu2.ne', div_le_div_iff₀ hu2 hu2]
    have : u ≤ 1 := by linarith
    have h3 : u ^ 3 ≤ 1 := pow_le_one₀ hu.le this
    nlinarith [mul_pos hu hu2]
  have hG0 : 0 ≤ 1 / u ^ 2 + 8 * u := by positivity
  have hτ2 : τ ^ 2 ≤ (Cτ * u ^ 3) ^ 2 := pow_le_pow_left₀ hτ hτC 2
  have hCτ0 : 0 ≤ Cτ * u ^ 3 := le_trans hτ hτC
  constructor
  · calc τ ^ 2 * (1 / u ^ 2 + 8 * u) ≤ (Cτ * u ^ 3) ^ 2 * (9 / u ^ 2) :=
          mul_le_mul hτ2 hG (hG0) (sq_nonneg _)
      _ = (9 * Cτ ^ 2 * u ^ 2) * u ^ 4 / u ^ 2 * 1 := by field_simp
      _ ≤ κ * u ^ 2 := by
          have hu2 : 0 < u ^ 2 := by positivity
          have : (9 * Cτ ^ 2 * u ^ 2) * u ^ 4 / u ^ 2 = (9 * Cτ ^ 2 * u ^ 2) * u ^ 2 := by
            field_simp
          rw [mul_one, this]
          nlinarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg u)]
  · calc Cd * τ * (1 / u ^ 2 + 8 * u) ≤ Cd * (Cτ * u ^ 3) * (9 / u ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hτC hCd) hG hG0
          positivity
      _ = 9 * Cd * Cτ * u := by field_simp
      _ ≤ 1 := h9

/-- `N^{-2/3} = u²` and `N u³ = 1` for `u = N^{-1/3}`, `N > 0`. -/
theorem pt_u_facts (N : ℝ) (hN : 0 < N) :
    N ^ (-(2 / 3 : ℝ)) = (N ^ (-(1 / 3 : ℝ))) ^ 2 ∧ N * (N ^ (-(1 / 3 : ℝ))) ^ 3 = 1 := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hN.ne']

/-- `1/N = u³` for `u = N^{-1/3}`. -/
theorem pt_inv_eq (N u : ℝ) (hN : 0 < N) (hu : N * u ^ 3 = 1) : 1 / N = u ^ 3 := by
  field_simp
  linarith [hu]

/-- The dynamical factor at the scale `u`: `u²/(u²)² + 2·1/N/(u/2)² = 1/u² + 8u`. -/
theorem pt_Gform (N u : ℝ) (hN : 0 < N) (hu0 : 0 < u) (hu : N * u ^ 3 = 1) :
    u ^ 2 / (u ^ 2) ^ 2 + 2 * 1 / N / (u / 2) ^ 2 = 1 / u ^ 2 + 8 * u := by
  have hinv := pt_inv_eq N u hN hu
  have : 2 * 1 / N = 2 * (1 / N) := by ring
  rw [this, hinv]
  field_simp
  ring

/-- `ε < t²/(3NP)` gives `ε ≤ d/3` when `t²/(NP) ≤ d`. -/
theorem pt_eps_le (ε t N P d : ℝ) (hN : 0 < N) (hP : 0 < P) (h : ε * N * P < t ^ 2 / 3)
    (hd : t ^ 2 / (N * P) ≤ d) : ε ≤ d / 3 := by
  have h1 : ε * (N * P) < t ^ 2 / 3 := by nlinarith
  have h2 : ε < t ^ 2 / (3 * (N * P)) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have h3 : t ^ 2 / (3 * (N * P)) = (t ^ 2 / (N * P)) / 3 := by
    field_simp
  linarith

/-- The probability factor: `c N² (t²/(NP))³ = c t⁶ N⁻¹ P^{-3}`. -/
theorem pt_prob_eq (c t N P : ℝ) (hN : 0 < N) (hP : 0 < P) :
    c * N ^ 2 * (t ^ 2 / (N * P)) ^ 3 = c * (t ^ 2) ^ 3 * N⁻¹ * P ^ (-3 : ℤ) := by
  rw [zpow_neg, zpow_ofNat]
  field_simp

end ChaosF.BarrierProofs
