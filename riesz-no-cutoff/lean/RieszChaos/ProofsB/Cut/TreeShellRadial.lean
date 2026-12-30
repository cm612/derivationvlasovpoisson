module

public import RieszChaos.ProofsB.Cut.TreeShellPointwise
public import RieszChaos.ProofsB.Cut.RepOrdinaryRadial

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- A retained shell uses its own radial mass, including its boundary. -/
theorem cut_tree_shell_radial (D : CutTrial) (hD : cut_is_score D)
    {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → Z ∈ cut_chart_good D s N →
      (∀ k : Fin N, japaneseBracket (Z k) ≤ (N : ℝ)^η) →
      ∀ u ∈ Icc 0 (signH D.row N), ∀ r > 0,
      ENNReal.ofReal (cut_tree_shell_raw D n N s i j r u Z) ≤
        ENNReal.ofReal (C * (N : ℝ)^η) *
          cut_tree_radial (2*r) D.row.d (cut_tree_position D n N s i j u Z) := by
  obtain ⟨C,hC,H⟩ := cut_repeat_ordinary_radial D hD hη
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with N H
  intro s hs n hn i j Z hij hg ht u hu r hr
  let y := cut_tree_position D n N s i j u Z
  by_cases hS : r ≤ ‖y‖ ∧ ‖y‖ ≤ 2*r
  · rw [show cut_tree_shell_raw D n N s i j r u Z = |cut_raw D n N s i j u Z| from ite_eq_left hS]
    refine (H s hs n hn i j Z hij hg ht u hu).trans (mul_le_mul' le_rfl ?_)
    have hmem : y ∈ Metric.ball (0 : Pos) (2*(2*r)) := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith [hS.2]
    unfold cut_tree_radial
    rw [indicator_of_mem hmem]
    by_cases hb : y ∈ Metric.ball (0 : Pos) (2*signRstar D.row N)
    · rw [indicator_of_mem hb]
    · rw [indicator_of_notMem hb]; exact zero_le
  · rw [show cut_tree_shell_raw D n N s i j r u Z = 0 from ite_eq_right hS, ENNReal.ofReal_zero]
    exact zero_le

/-- Multiplying the retained shell mass by the duration cap removes the
negative shell power. This calculation is uniform down to the force cutoff. -/
theorem cut_tree_shell_radial_cost {r R d : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hd : 0 ≤ d) :
    ENNReal.ofReal (r ^ (-1+d)) * (∫⁻ y, cut_tree_radial (2*r) d y) ≤
      ENNReal.ofReal
        ((4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) * (2 : ℝ) ^ (1+d) * R ^ (2*d)) := by
  rw [cut_tree_radial_integral (by positivity) hd, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have heq : r ^ (-1+d) * ((4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * (2*r)^(1+d)) =
      (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * (2:ℝ)^(1+d) * r^(2*d) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
      show 2*d = (-1+d)+(1+d) by ring, Real.rpow_add hr (-1+d) (1+d)]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrR (by positivity)) (by positivity [Real.pi_pos])

end RieszChaos.ProofsB
