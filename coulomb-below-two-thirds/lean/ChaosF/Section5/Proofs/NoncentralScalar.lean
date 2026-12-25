module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

noncomputable def ncF0 (u : ℝ) : ℝ := u*min u 1

/-- Uniform positive majorant of a truncated square; the error is
nonnegative, which is essential. -/
theorem nc_min_square (B e c R : ℝ) (hB : 1≤B) (he : 0≤e) (hc : 0≤c) (hR : 0≤R)
    (h : 1≤c ∨ e≤B*(c+R)) :
    min 1 (e^2)≤2*B^2*(ncF0 c+R) := by
  have hB0 : 0≤B := zero_le_one.trans hB
  have hB2 : 1≤B^2 := one_le_pow₀ hB
  by_cases hc1 : 1≤c
  · unfold ncF0
    rw [min_eq_right hc1,mul_one]
    exact (min_le_left _ _).trans (by nlinarith [mul_le_mul hB2 hc1 zero_le_one (sq_nonneg B)])
  · have hc' : c≤1 := le_of_not_ge hc1
    have he' := h.resolve_left hc1
    by_cases hR1 : 1≤R
    · exact (min_le_left _ _).trans (by
        have hcn : 0≤ncF0 c := mul_nonneg hc (le_min hc zero_le_one)
        nlinarith [mul_le_mul hB2 hR1 zero_le_one (sq_nonneg B)])
    · have hR' : R≤1 := le_of_not_ge hR1
      unfold ncF0
      rw [min_eq_left hc']
      calc
        _ ≤ e^2 := min_le_right _ _
        _ ≤ (B*(c+R))^2 := pow_le_pow_left₀ he he' 2
        _ ≤ 2*B^2*(c*c+R) := by
          have h1 : (c+R)^2≤2*(c^2+R^2) := by nlinarith [sq_nonneg (c-R)]
          have h2 : R^2≤R := by nlinarith only [mul_le_mul_of_nonneg_left hR' hR]
          have h3 := mul_le_mul_of_nonneg_left (show (c+R)^2≤2*(c^2+R) by linarith) (sq_nonneg B)
          nlinarith only [h3]

/-- On the large-increment alternative the clipped linear term is
controlled by the same positive majorants. -/
theorem nc_large_linear (e₁ e₂ c : ℝ) (he₁ : 0≤e₁) (he₂ : 0≤e₂) (hc : 0≤c)
    (hlarge : 1<e₁ ∨ 1<e₂) :
    c≤min 1 (e₁^2)+min 1 (e₂^2)+ncF0 c := by
  have hmin₁ : 0≤min 1 (e₁^2) := le_min zero_le_one (sq_nonneg _)
  have hmin₂ : 0≤min 1 (e₂^2) := le_min zero_le_one (sq_nonneg _)
  by_cases hc' : 1≤c
  · unfold ncF0; rw [min_eq_right hc',mul_one]; linarith
  · have hcn : 0≤ncF0 c := mul_nonneg hc (le_min hc zero_le_one)
    rcases hlarge with h₁|h₂
    · rw [min_eq_left (by nlinarith : 1≤e₁^2)]
      linarith
    · rw [min_eq_left (by nlinarith : 1≤e₂^2)]
      linarith

/-- The nonlinear positive decoupling inequality used for clipped
row norms, stated in rescaled scalar variables. -/
theorem ncF0_mono {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    ncF0 x≤ncF0 y := by
  unfold ncF0
  exact mul_le_mul hxy (min_le_min hxy le_rfl) (le_min hx zero_le_one) (hx.trans hxy)

theorem ncF0_sum_majorant (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    ncF0 (x+y)≤ncF0 (2*x)+ncF0 (2*y) := by
  have hX : 0≤ncF0 (2*x) := by unfold ncF0; positivity
  have hY : 0≤ncF0 (2*y) := by unfold ncF0; positivity
  by_cases h : x≤y
  · exact (ncF0_mono (by positivity) (by linarith : x+y≤2*y)).trans (by linarith)
  · exact (ncF0_mono (by positivity) (by linarith : x+y≤2*x)).trans (by linarith)

end ChaosF.Proofs
