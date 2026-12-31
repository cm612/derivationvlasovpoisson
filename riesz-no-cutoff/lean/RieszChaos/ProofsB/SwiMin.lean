module

public import RieszChaos.Estimates.SignFacts

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos


/-- Expansion of the squared norm of `Y + τ W`. -/
theorem swi_norm_add_smul_sq (Y W : Pos) (τ : ℝ) :
    ‖Y + τ • W‖ ^ 2 = ‖Y‖ ^ 2 + 2 * τ * ⟪Y, W⟫_ℝ + τ ^ 2 * ‖W‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- Positivity of the switch radius for `N ≥ 1`. -/
theorem swi_radius_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (W : Pos) :
    0 < predictionRadius row N (signB row N) W :=
  predictionRadius_pos row hN (lengthScale_pos _ hN) W

/-- The switch length is positive for `N ≥ 1`. -/
theorem swi_m_pos (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) : 0 < signm row N :=
  lengthScale_pos _ hN

/-- Closed form of the quadratic in `τ`. -/
theorem swi_quadratic_eq (row : ScalesRow) (N : ℕ) (Y W : Pos) (τ : ℝ) :
    switchQuadratic row N Y W τ =
      (‖Y‖ ^ 2 + 2 * τ * ⟪Y, W⟫_ℝ + τ ^ 2 * ‖W‖ ^ 2) /
          predictionRadius row N (signB row N) W ^ 2 + τ ^ 2 / signm row N ^ 2 := by
  unfold switchQuadratic
  rw [swi_norm_add_smul_sq]

/-- The quadratic at its explicit minimiser is at most its value at any `τ`. -/
theorem swi_minimiser_le (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Y W : Pos) (τ : ℝ) :
    switchQuadratic row N Y W (switchMinimizer row N Y W) ≤ switchQuadratic row N Y W τ := by
  have hB := swi_radius_pos row hN W
  have hm := swi_m_pos row hN
  set B := predictionRadius row N (signB row N) W with hBdef
  set m := signm row N with hmdef
  set n := ‖W‖ ^ 2 with hn
  have hn0 : 0 ≤ n := by positivity
  have hD : n + B ^ 2 / m ^ 2 ≠ 0 := by positivity
  have key : switchQuadratic row N Y W τ - switchQuadratic row N Y W (switchMinimizer row N Y W)
      = (n / B ^ 2 + 1 / m ^ 2) * (τ - switchMinimizer row N Y W) ^ 2 := by
    rw [swi_quadratic_eq, swi_quadratic_eq]
    unfold switchMinimizer
    rw [← hBdef, ← hmdef, ← hn]
    field_simp
    ring
  have hnonneg : 0 ≤ (n / B ^ 2 + 1 / m ^ 2) * (τ - switchMinimizer row N Y W) ^ 2 := by
    positivity
  linarith

/-- Closed form of the switch minimum (TeX 1505–1506). -/
theorem swi_minimum_formula (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Y W : Pos) :
    switchMinimum row N Y W =
      ‖Y‖ ^ 2 / predictionRadius row N (signB row N) W ^ 2 -
        ⟪Y, W⟫_ℝ ^ 2 * signm row N ^ 2 /
          (predictionRadius row N (signB row N) W ^ 2 *
            (‖W‖ ^ 2 * signm row N ^ 2 + predictionRadius row N (signB row N) W ^ 2)) := by
  have hB := swi_radius_pos row hN W
  have hm := swi_m_pos row hN
  unfold switchMinimum
  rw [swi_quadratic_eq]
  unfold switchMinimizer
  field_simp
  ring

/-- The switch minimum is nonnegative. -/
theorem swi_minimum_nonneg (row : ScalesRow) (N : ℕ) (Y W : Pos) :
    0 ≤ switchMinimum row N Y W := by
  unfold switchMinimum switchQuadratic
  positivity

/-- The switch minimum is at most its value at `τ = 0`, namely `|Y|²/B²`. -/
theorem swi_minimum_le_zero (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Y W : Pos) :
    switchMinimum row N Y W ≤ ‖Y‖ ^ 2 / predictionRadius row N (signB row N) W ^ 2 := by
  have h := swi_minimiser_le row hN Y W 0
  have h0 : switchQuadratic row N Y W 0 =
      ‖Y‖ ^ 2 / predictionRadius row N (signB row N) W ^ 2 := by
    unfold switchQuadratic; simp
  unfold switchMinimum
  linarith

/-- The minimiser is controlled by the minimum: `(τ*/m)² ≤ min`. -/
theorem swi_minimizer_sq_le (row : ScalesRow) {N : ℕ} (_hN : 1 ≤ N) (Y W : Pos) :
    switchMinimizer row N Y W ^ 2 / signm row N ^ 2 ≤ switchMinimum row N Y W := by
  unfold switchMinimum switchQuadratic
  have h : 0 ≤ ‖Y + switchMinimizer row N Y W • W‖ ^ 2 /
      predictionRadius row N (signB row N) W ^ 2 := by positivity
  linarith

/-- On the support `S = 1` the minimiser satisfies `|τ| ≤ 3 m` (TeX 1508–1514). -/
theorem swi_minimizer_le_on_support (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (Y W : Pos)
    (hS : switchMinimum row N Y W ≤ 8) :
    |switchMinimizer row N Y W| ≤ 3 * signm row N := by
  have h1 := swi_minimizer_sq_le row hN Y W
  have hm := swi_m_pos row hN
  have h2 : switchMinimizer row N Y W ^ 2 ≤ 9 * signm row N ^ 2 := by
    have h3 : switchMinimizer row N Y W ^ 2 / signm row N ^ 2 ≤ 8 := le_trans h1 hS
    rw [div_le_iff₀ (by positivity)] at h3
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

end RieszChaos.ProofsB
