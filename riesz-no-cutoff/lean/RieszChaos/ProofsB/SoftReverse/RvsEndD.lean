module

public import RieszChaos.ProofsB.SoftReverse.RvsEndA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos.ProofsB

/-- The Hilbert-Schmidt bound `H ≤ (1/2000) L` from `√H ≤ 2x + δ`, `x² ≤ L/20000`, `δ² ≤ 1/10000`. -/
lemma rvsEnd_hs_bound (H x δ L : ℝ) (hH0 : 0 ≤ H) (hx0 : 0 ≤ x) (hδ0 : 0 ≤ δ)
    (hsq : Real.sqrt H ≤ 2 * x + δ) (hx2 : x ^ 2 ≤ (1 / 20000) * L)
    (hδ2 : δ ^ 2 ≤ 1 / 10000) (hL : 2 ≤ L) :
    H ≤ (1 / 2000) * L := by
  have hs0 : 0 ≤ Real.sqrt H := Real.sqrt_nonneg H
  have hHs : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH0
  have h1 : Real.sqrt H ^ 2 ≤ (2 * x + δ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (2 * x - δ)]

/-- `|u² - x²| ≤ δ (2x + δ)` when `|u - x| ≤ δ`, `u, x, δ ≥ 0`. -/
lemma rvsEnd_sq_diff (u x δ : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (h : |u - x| ≤ δ) : |u ^ 2 - x ^ 2| ≤ δ * (2 * x + δ) := by
  have h1 : u - x ≤ δ := (abs_le.mp h).2
  have h2 : -δ ≤ u - x := (abs_le.mp h).1
  have e : u ^ 2 - x ^ 2 = (u - x) * (u + x) := by ring
  rw [e, abs_mul]
  have hs : |u + x| ≤ 2 * x + δ := by
    rw [abs_le]
    constructor <;> nlinarith
  have hd : |u - x| ≤ δ := h
  calc |u - x| * |u + x| ≤ δ * |u + x| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ ≤ δ * (2 * x + δ) := mul_le_mul_of_nonneg_left hs hδ

/-- The squared product `(x/φ)²` is at most `(1/20000)(1/φ)` when `x² ≤ (1/20000) log φ`. -/
lemma rvsEnd_sq_small (φ x : ℝ) (hφ : 1 ≤ φ) (hx : x ^ 2 ≤ (1 / 20000) * Real.log φ) :
    (1 / φ * x) ^ 2 ≤ (1 / 20000) * (1 / φ) := by
  have hpos : 0 < φ := by linarith
  have hlog : Real.log φ ≤ φ := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have e : (1 / φ * x) ^ 2 = x ^ 2 * (1 / φ) ^ 2 := by ring
  rw [e]
  have hq : 0 ≤ (1 / φ) ^ 2 := sq_nonneg _
  calc x ^ 2 * (1 / φ) ^ 2 ≤ ((1 / 20000) * Real.log φ) * (1 / φ) ^ 2 :=
        mul_le_mul_of_nonneg_right hx hq
    _ ≤ ((1 / 20000) * φ) * (1 / φ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) hq
    _ = (1 / 20000) * (1 / φ) := by field_simp

/-- `(1/φ_j) x_j → 0` when `x_j² ≤ (1/20000) log φ_j`, `x_j ≥ 0`, `φ_j → ∞`. -/
lemma rvsEnd_delta_x (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hφ1 : ∀ j, 1 ≤ φ j)
    (x : ℕ → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hx : ∀ j, x j ^ 2 ≤ (1 / 20000) * Real.log (φ j)) :
    Tendsto (fun j => 1 / (φ j : ℝ) * x j) atTop (𝓝 0) := by
  have hφR : Tendsto (fun j => (φ j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ
  have hφ1R : ∀ j, (1 : ℝ) ≤ (φ j : ℝ) := fun j => by exact_mod_cast hφ1 j
  have hinv : Tendsto (fun j => 1 / (φ j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hφR
  have hsq : Tendsto (fun j => (1 / (φ j : ℝ) * x j) ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun j => (1 / 20000 : ℝ) * (1 / (φ j : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.const_mul (1 / 20000 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun j => sq_nonneg _) (fun j => rvsEnd_sq_small (φ j) (x j) (hφ1R j) (hx j))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr (fun j => ?_)
  simp only [Function.comp]
  rw [Real.sqrt_sq (mul_nonneg (by positivity) (hx0 j))]

end RieszChaos.ProofsB
