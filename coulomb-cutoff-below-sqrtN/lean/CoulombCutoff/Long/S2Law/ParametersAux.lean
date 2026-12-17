module

public import CoulombCutoff.Long.S2Law.Conventions

/-!
# Auxiliary lemmas for `largecost_inequalities` (rev3 §2.2, `eq:largecost`)

Exponent arithmetic (`largecost_exponents`) and the rewriting of `N, ε, η, M, p, τ, m, ...` as
powers of `L = N^{1/42}`.
-/

@[expose] public section

namespace CoulombCutoff

set_option maxHeartbeats 4000000 in
/-- The exponent inequalities of `eq:largecost` (rev3 L627-644), with margin `κ/10`; a finite case
check on the maxima (heavy linarith search, hence the local heartbeat bump). -/
theorem largecost_exponents {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    let y := yExp β; let a := aExp β κ; let γ := gammaExp β κ; let e := eExp β κ
    let aM := max 0 (9 * y / 10 - 21 / 10) + 7 * κ; let m1 := max (aStar β) (2 * y)
    42 - 2 * γ - 2 * e + aM ≤ a - κ / 10 ∧
    -3 * γ + 2 * y + e ≤ a - κ / 10 ∧
    -2 * e + m1 + 42 * β ≤ -κ / 10 ∧
    -γ + 2 * y + aM ≤ -κ / 10 ∧
    -(84 - 3 * e - 84 * β + 4 * aM) ≤ a - κ / 10 ∧
    -e + m1 ≤ -21 * (1 - β) - κ / 10 ∧
    -e - 21 * (1 - β) ≤ -42 * β - κ / 10 ∧
    42 - 3 * e ≤ -κ / 10 ∧
    -3 * e + 84 * β ≤ a - κ / 10 ∧
    a ≤ 5.2082 := by
  obtain ⟨h1, h2⟩ := hβ
  obtain ⟨k1, k2⟩ := hκ
  intro y a γ e aM m1
  have hy : y = 42 * β - 21 := rfl
  have ha : a = max ((42 + 4 * y) / 11) ((29 * y - 21) / 10) + 10 * κ := rfl
  have hγ : γ = max ((42 + 4 * y) / 11) ((29 * y - 21) / 10) + 9 * κ := rfl
  have he : e = max (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2) + 12 * κ := rfl
  have hm1 : m1 = max ((42 + 4 * y) / 11) (2 * y) := rfl
  have haM : aM = max 0 (9 * y / 10 - 21 / 10) + 7 * κ := rfl
  clear_value y a γ e aM m1
  rcases max_choice ((42 + 4 * y) / 11) ((29 * y - 21) / 10) with h1' | h1' <;>
  rcases max_choice (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2) with h2' | h2' <;>
  rcases max_choice ((42 + 4 * y) / 11) (2 * y) with h3' | h3' <;>
  rcases max_choice 0 (9 * y / 10 - 21 / 10) with h4' | h4' <;>
  rw [h1'] at ha hγ <;> rw [h2'] at he <;> rw [h3'] at hm1 <;> rw [h4'] at haM <;>
  · have := le_max_left ((42 + 4 * y) / 11) ((29 * y - 21) / 10)
    have := le_max_right ((42 + 4 * y) / 11) ((29 * y - 21) / 10)
    have := le_max_left (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2)
    have := le_max_right (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2)
    have := le_max_left ((42 + 4 * y) / 11) (2 * y)
    have := le_max_right ((42 + 4 * y) / 11) (2 * y)
    have := le_max_left (0:ℝ) (9 * y / 10 - 21 / 10)
    have := le_max_right (0:ℝ) (9 * y / 10 - 21 / 10)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

open Real in
/-- Logarithms of the scales, in terms of `ℓ = log L`. -/
theorem largecost_logs (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    0 < lScale N ∧ 1 ≤ lScale N ∧
    Real.log (N : ℝ) = 42 * Real.log (lScale N) ∧
    Real.log (cutoffScale β N) = -(42 * β) * Real.log (lScale N) ∧
    Real.log (etaScale β N) = -(21 * (1 - β)) * Real.log (lScale N) ∧
    Real.log (MLong β N) = 2 * yExp β * Real.log (lScale N) ∧
    Real.log (pLong β κ N) = aExp β κ * Real.log (lScale N) ∧
    Real.log (tauLong β κ N) = -gammaExp β κ * Real.log (lScale N) ∧
    Real.log (mLong β κ N) = -eExp β κ * Real.log (lScale N) ∧
    Real.log (M1Long β N) = max (aStar β) (2 * yExp β) * Real.log (lScale N) ∧
    Real.log (AStarLong β κ N) =
      (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ) * Real.log (lScale N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < lScale N := Real.rpow_pos_of_pos hNp _
  have hx1 : 1 ≤ lScale N := Real.one_le_rpow hN1 (by norm_num)
  have hlN : Real.log (N : ℝ) = 42 * Real.log (lScale N) := by
    unfold lScale
    rw [Real.log_rpow hNp]; ring
  have hlε : Real.log (cutoffScale β N) = -(42 * β) * Real.log (lScale N) := by
    unfold cutoffScale; rw [Real.log_rpow hNp, hlN]; unfold lScale; rw [Real.log_rpow hNp]; ring
  refine ⟨hx, hx1, hlN, hlε, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold etaScale
    have hεp : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
    rw [Real.log_rpow (mul_pos hNp hεp), Real.log_mul hNp.ne' hεp.ne', hlN, hlε]; ring
  · unfold MLong
    have hεp : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
    rw [Real.log_inv, Real.log_mul hNp.ne' (by positivity), Real.log_pow, hlN, hlε]
    unfold yExp; push_cast; ring
  · unfold pLong; rw [Real.log_rpow hx]
  · unfold tauLong; rw [Real.log_rpow hx]
  · unfold mLong; rw [Real.log_rpow hx]
  · unfold M1Long; rw [Real.log_rpow hx]
  · unfold AStarLong; rw [Real.log_rpow hx]

end CoulombCutoff
