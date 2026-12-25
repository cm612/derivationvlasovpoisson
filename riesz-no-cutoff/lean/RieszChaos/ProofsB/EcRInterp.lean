module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open Set

namespace RieszChaos.ProofsB

/-! ## Task (2): one-variable interpolation for first derivatives

If `g` has bounded values `|g| ≤ a` and bounded second derivative `|g''| ≤ M`,
then its first derivative is bounded by `2a/h + M h` for every `h > 0`, hence by
`2 √(2aM)`.  This is the elementary step behind the joint continuity of the
phase gradient of the kernel from a uniform second-derivative bound. -/

/-- The first derivative is `M`-Lipschitz when the second derivative is bounded by `M`. -/
lemma ecr_deriv_lipschitz {g1 g2 : ℝ → ℝ} {M : ℝ}
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) (hM : ∀ x, |g2 x| ≤ M) (x y : ℝ) :
    |g1 y - g1 x| ≤ M * |y - x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g1) (f' := g2) (s := (univ : Set ℝ)) (x := x) (y := y) (C := M)
    (fun z _ => (hg1 z).hasDerivWithinAt) (fun z _ => by simpa using hM z)
    convex_univ (mem_univ x) (mem_univ y)
  simpa [Real.norm_eq_abs] using h

/-- Taylor remainder: `|g(x+h) - g(x) - g'(x) h| ≤ M h²` when `|g''| ≤ M`. -/
lemma ecr_taylor_remainder {g g1 g2 : ℝ → ℝ} {M : ℝ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (hM : ∀ x, |g2 x| ≤ M) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |g (x + h) - g x - g1 x * h| ≤ M * h * h := by
  set φ : ℝ → ℝ := fun y => g y - g x - g1 x * (y - x) with hφ
  have hφd : ∀ y ∈ Icc x (x + h), HasDerivWithinAt φ (g1 y - g1 x) (Icc x (x + h)) y := by
    intro y _
    have h1 : HasDerivAt φ (g1 y - g1 x * 1) y := by
      have hid : HasDerivAt (fun z : ℝ => z - x) 1 y := (hasDerivAt_id y).sub_const x
      exact ((hg y).sub_const (g x)).sub (hid.const_mul (g1 x))
    simpa using h1.hasDerivWithinAt
  have hbound : ∀ y ∈ Icc x (x + h), ‖g1 y - g1 x‖ ≤ M * h := by
    intro y hy
    rw [Real.norm_eq_abs]
    refine (ecr_deriv_lipschitz hg1 hM x y).trans ?_
    have : |y - x| ≤ h := by
      rw [abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
    exact mul_le_mul_of_nonneg_left this (le_trans (abs_nonneg _) (hM x))
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := fun y => g1 y - g1 x) (s := Icc x (x + h)) (x := x) (y := x + h)
    (C := M * h) hφd hbound (convex_Icc _ _)
    (left_mem_Icc.2 (show x ≤ x + h by linarith)) (right_mem_Icc.2 (show x ≤ x + h by linarith))
  have hφx : φ x = 0 := by simp [hφ]
  have hφ' : φ (x + h) = g (x + h) - g x - g1 x * h := by
    simp only [hφ]; ring_nf
  rw [hφx, sub_zero, hφ', Real.norm_eq_abs] at key
  have hn : ‖x + h - x‖ = h := by
    rw [Real.norm_eq_abs, show x + h - x = h by ring, abs_of_nonneg hh]
  rw [hn] at key
  simpa [Real.norm_eq_abs, mul_assoc] using key

/-- **Interpolation.** If `|g| ≤ a` and `|g''| ≤ M` then `|g'(x)| ≤ 2a/h + M h` for
every `h > 0`. -/
theorem ecr_deriv_le_interp {g g1 g2 : ℝ → ℝ} {a M : ℝ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (ha : ∀ x, |g x| ≤ a) (hM : ∀ x, |g2 x| ≤ M) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    |g1 x| ≤ 2 * a / h + M * h := by
  have hT := ecr_taylor_remainder hg hg1 hM x hh.le
  have h1 : |g1 x| * h ≤ 2 * a + M * h * h := by
    have hA : |g (x + h) - g x| ≤ 2 * a := by
      have := abs_sub (g (x + h)) (g x)
      linarith [ha (x + h), ha x]
    have hsub := abs_sub (g (x + h) - g x) (g (x + h) - g x - g1 x * h)
    have hAB : g (x + h) - g x - (g (x + h) - g x - g1 x * h) = g1 x * h := by ring
    rw [hAB, abs_mul, abs_of_pos hh] at hsub
    linarith
  have h2 : |g1 x| ≤ (2 * a + M * h * h) / h := by
    rw [le_div_iff₀ hh]
    linarith
  calc |g1 x| ≤ (2 * a + M * h * h) / h := h2
    _ = 2 * a / h + M * h := by
      field_simp

/-- Square-root form of the interpolation: `|g'(x)| ≤ 2 √(2 a M)` when `a, M > 0`. -/
theorem ecr_deriv_le_sqrt_interp {g g1 g2 : ℝ → ℝ} {a M : ℝ}
    (hg : ∀ x, HasDerivAt g (g1 x) x) (hg1 : ∀ x, HasDerivAt g1 (g2 x) x)
    (ha : ∀ x, |g x| ≤ a) (hM : ∀ x, |g2 x| ≤ M) (ha0 : 0 < a) (hM0 : 0 < M) (x : ℝ) :
    |g1 x| ≤ 2 * Real.sqrt (2 * a * M) := by
  have hpos : 0 < 2 * a / M := div_pos (by linarith) hM0
  set h : ℝ := Real.sqrt (2 * a / M) with hhdef
  have hh : 0 < h := Real.sqrt_pos.2 hpos
  have hsq : h * h = 2 * a / M := Real.mul_self_sqrt hpos.le
  have hMh2 : M * (h * h) = 2 * a := by
    rw [hsq]; field_simp
  have hmain := ecr_deriv_le_interp hg hg1 ha hM x hh
  have ha_h : 2 * a / h = M * h := by
    rw [div_eq_iff hh.ne']
    linear_combination -hMh2
  have hM_h : M * h = Real.sqrt (2 * a * M) := by
    rw [← Real.sqrt_sq (show 0 ≤ M * h by positivity)]
    congr 1
    linear_combination M * hMh2
  rw [ha_h, hM_h] at hmain
  linarith [hmain]

end RieszChaos.ProofsB
