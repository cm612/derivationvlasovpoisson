module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.Basic

/-!
# Piecewise linear interpolation on the integers

For node values `v : ℤ → ℝ` the function `piLin v` is the piecewise linear interpolant
of `v` at the integers. This file proves the deterministic facts used in the Kolmogorov-Chentsov
argument of `VPFPChaos/Infra/Wiener`:

* `piLin v` is continuous, takes the values `v j` at integers, and is affine on each cell
  `[j, j+1]`;
* the level comparison: passing from the grid of mesh `h` to the grid of mesh `h/2`, the
  interpolant changes, on a cell, by at most the two increments of the finer grid.
-/

@[expose] public section

namespace VPFPChaos.Wiener

open Set

/-- Piecewise linear interpolant of the node values `v j` at the integers. -/
noncomputable def piLin (v : ℤ → ℝ) (x : ℝ) : ℝ :=
  v ⌊x⌋ + (x - ⌊x⌋) * (v (⌊x⌋ + 1) - v ⌊x⌋)

/-- The interpolant takes the node values at integers. -/
lemma piLin_int (v : ℤ → ℝ) (j : ℤ) : piLin v j = v j := by
  simp [piLin]

/-- On a closed cell `[j, j+1]` the interpolant is affine. -/
lemma piLin_eq_affine (v : ℤ → ℝ) {j : ℤ} {x : ℝ} (h1 : (j : ℝ) ≤ x) (h2 : x ≤ j + 1) :
    piLin v x = v j + (x - j) * (v (j + 1) - v j) := by
  rcases h2.lt_or_eq with h2 | h2
  · have hf : ⌊x⌋ = j := Int.floor_eq_iff.mpr ⟨h1, h2⟩
    simp [piLin, hf]
  · have hf : ⌊x⌋ = j + 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    unfold piLin
    rw [hf, h2]
    push_cast
    ring

/-- The interpolant is continuous on each cell. -/
lemma continuousOn_piLin_cell (v : ℤ → ℝ) (j : ℤ) :
    ContinuousOn (piLin v) (Icc (j : ℝ) (j + 1)) := by
  have hc : Continuous (fun x : ℝ => v j + (x - j) * (v (j + 1) - v j)) := by fun_prop
  refine hc.continuousOn.congr ?_
  intro x hx
  exact piLin_eq_affine v hx.1 hx.2

/-- The piecewise linear interpolant is continuous. -/
lemma continuous_piLin (v : ℤ → ℝ) : Continuous (piLin v) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have h2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  have hc0 := continuousOn_piLin_cell v (⌊x⌋ - 1)
  have hc1 := continuousOn_piLin_cell v ⌊x⌋
  have hU := ContinuousOn.union_of_isClosed hc0 hc1 isClosed_Icc isClosed_Icc
  have hmid : ((⌊x⌋ - 1 : ℤ) : ℝ) + 1 = (⌊x⌋ : ℝ) := by push_cast; ring
  have hle1 : ((⌊x⌋ - 1 : ℤ) : ℝ) + 1 ≤ (⌊x⌋ : ℝ) + 1 := by push_cast; linarith
  rw [hmid] at hU
  have hle2 : ((⌊x⌋ - 1 : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by push_cast; linarith
  rw [Icc_union_Icc_eq_Icc hle2 (by linarith)] at hU
  apply ContinuousOn.continuousAt hU
  apply Icc_mem_nhds
  · push_cast; linarith
  · linarith

/-- For reals: `|s (a - b)| ≤ |a| + |b|` when `0 ≤ s ≤ 1`. -/
lemma abs_mul_sub_le (a b s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |s * (a - b)| ≤ |a| + |b| := by
  rw [abs_mul, abs_of_nonneg h0]
  have h2 : |a - b| ≤ |a| + |b| := abs_sub a b
  have h3 : s * |a - b| ≤ 1 * |a - b| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  linarith

/-- Level comparison. Let `w` be the nodes of a grid of mesh `h/2`, and let `x` lie in the cell
`[j, j+1]`, with `s = x - j`. The interpolant of `w` at `2x` differs from the linear
interpolation between `w (2j)` and `w (2j+2)` by at most the two finer increments
`|w (2j+1) - w (2j)|` and `|w (2j+2) - w (2j+1)|`. -/
lemma abs_piLin_double_sub_le (w : ℤ → ℝ) (x : ℝ) :
    |piLin w (2 * x) - (w (2 * ⌊x⌋) + (x - ⌊x⌋) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋)))| ≤
      |w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)| + |w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1)| := by
  have hx1 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
  have hx2 : x < ((⌊x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  have hs0 : 0 ≤ x - ⌊x⌋ := by linarith
  have hs1 : x - ⌊x⌋ < 1 := by linarith
  rcases lt_or_ge (x - ⌊x⌋) (1 / 2) with hs | hs
  · -- here `⌊2x⌋ = 2⌊x⌋`
    have hf : ⌊2 * x⌋ = 2 * ⌊x⌋ := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hval : piLin w (2 * x) =
        w (2 * ⌊x⌋) + (2 * (x - ⌊x⌋)) * (w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)) := by
      unfold piLin
      rw [hf]
      push_cast
      ring
    rw [hval]
    have key : w (2 * ⌊x⌋) + (2 * (x - ⌊x⌋)) * (w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)) -
        (w (2 * ⌊x⌋) + (x - ⌊x⌋) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋))) =
        (x - ⌊x⌋) * ((w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)) - (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1))) := by
      ring
    rw [key]
    exact abs_mul_sub_le _ _ _ hs0 hs1.le
  · -- here `⌊2x⌋ = 2⌊x⌋ + 1`
    have hf : ⌊2 * x⌋ = 2 * ⌊x⌋ + 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have h2 : (2 * ⌊x⌋ + 1 + 1 : ℤ) = 2 * ⌊x⌋ + 2 := by ring
    have hval : piLin w (2 * x) =
        w (2 * ⌊x⌋ + 1) + (2 * (x - ⌊x⌋) - 1) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1)) := by
      unfold piLin
      rw [hf, h2]
      push_cast
      ring
    rw [hval]
    have key : w (2 * ⌊x⌋ + 1) + (2 * (x - ⌊x⌋) - 1) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1)) -
        (w (2 * ⌊x⌋) + (x - ⌊x⌋) * (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋))) =
        (1 - (x - ⌊x⌋)) * ((w (2 * ⌊x⌋ + 1) - w (2 * ⌊x⌋)) - (w (2 * ⌊x⌋ + 2) - w (2 * ⌊x⌋ + 1))) := by
      ring
    rw [key]
    exact abs_mul_sub_le _ _ _ (by linarith) (by linarith)

end VPFPChaos.Wiener
