module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The deterministic grid and the passage to all intervals (rev3 §6.1)

Realises the last paragraph of the proof of Theorem 3 (rev3 L2127-2133; node B.6.6, R3.6.6):
"take a deterministic grid of `O_T(1 + d_*^{-1})` points with cells of length at most `h₀/2` and
`𝒜`-mass at most `d_*`, using `eq:flux` and quantiles. Apply the estimate simultaneously to the grid
intervals of length at most `2 h₀`. Enclosing and inscribing grid intervals, allowing the empty set,
proves `eq:visitlaw` by monotonicity".

Lean form, abstract in the density `α ≥ 0` of the mass `𝒜(I) = ∫_I α` (for `eq:visitlaw`,
`α(t) = (π/2) ∫∫ |v - v'| f_t f_t`, integrable by `eq:flux`) and in the count `Cnt a b = C_{[a,b]}/(N² ε²)`:
* `visit_grid`: for `h, d > 0` there are `M ≤ T/h + 𝒜([0,T])/d + 1` cells `[s_i, s_{i+1}]` of
  length `≤ h` and mass `≤ d` covering `[0, T]` (explicit constant for `O_T(1 + d^{-1})`);
* `visit_grid_monotone`: if `Cnt` is nonnegative and monotone in the interval, and
  `|Cnt - 𝒜| ≤ err` on all grid intervals `[s_i, s_j]` of length `≤ 2 h₀` (cells of length `≤ h₀/2`,
  mass `≤ d`), then `|Cnt a b - 𝒜([a,b])| ≤ err + 2 d` for every `[a, b] ⊆ [0, T]` of length `≤ h₀`.

Differs from the paper: the cell-length bound is the parameter `h` (the paper takes `h = h₀/2`);
the count is an arbitrary monotone function (the proof only uses monotonicity of `C_I` and of
`𝒜`).

Main declarations: `visit_grid`, `visit_grid_monotone`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **The deterministic grid** (rev3 L2127-2130, R3.6.6; B.6.6): cells of length `≤ h` and mass
`≤ d`, at most `T/h + 𝒜([0,T])/d + 1` of them. -/
theorem visit_grid {α : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hα : ∀ t, 0 ≤ α t)
    (hint : IntervalIntegrable α volume 0 T) {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    ∃ (M : ℕ) (s : ℕ → ℝ), s 0 = 0 ∧ s M = T ∧ (∀ i < M, s i < s (i + 1)) ∧
      (∀ i < M, s (i + 1) - s i ≤ h ∧ ∫ t in (s i)..(s (i + 1)), α t ≤ d) ∧
      (M : ℝ) ≤ T / h + (∫ t in (0 : ℝ)..T, α t) / d + 1 := by
  sorry

/-- **Enclosing and inscribing grid intervals** (rev3 L2131-2133, R3.6.6; B.6.6): the estimate on
grid intervals of length `≤ 2 h₀` gives the estimate, with `2d` added, on every `[a, b] ⊆ [0, T]` of
length `≤ h₀`. -/
theorem visit_grid_monotone {α : ℝ → ℝ} {T h₀ d err : ℝ} (hT : 0 < T) (hh₀ : 0 < h₀)
    (hα : ∀ t, 0 ≤ α t) (hint : IntervalIntegrable α volume 0 T) (hd : 0 < d) (herr : 0 ≤ err)
    {Cnt : ℝ → ℝ → ℝ} (hCnt0 : ∀ a b, 0 ≤ Cnt a b)
    (hmono : ∀ a b a' b', a' ≤ a → b ≤ b' → Cnt a b ≤ Cnt a' b')
    {M : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0) (hsM : s M = T) (hmon : ∀ i < M, s i < s (i + 1))
    (hcell : ∀ i < M, s (i + 1) - s i ≤ h₀ / 2 ∧ ∫ t in (s i)..(s (i + 1)), α t ≤ d)
    (hgrid : ∀ i j, i ≤ j → j ≤ M → s j - s i ≤ 2 * h₀ →
      |Cnt (s i) (s j) - ∫ t in (s i)..(s j), α t| ≤ err)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hlen : b - a ≤ h₀) :
    |Cnt a b - ∫ t in a..b, α t| ≤ err + 2 * d := by
  sorry

end CoulombCutoff
