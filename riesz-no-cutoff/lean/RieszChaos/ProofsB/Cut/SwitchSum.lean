module

public import RieszChaos.ProofsB.Cut.SwitchShell
public import RieszChaos.ProofsB.Cut.SwitchNear

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Sum the near ball and the outer dyadic annuli up to any fixed cutoff. -/
theorem cut_switch_sum {α : ℝ} (hα : 0 ≤ α) (hα3 : α < 3) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {W : Pos} (hW : W ≠ 0) (n : ℕ) :
    let B := predictionRadius row N (signB row N) W
    let ρ := predictionRho row N (signB row N) W
    let A := {Y : Pos | ‖Y‖ < 2 ^ (n + 1) * B ∧ switchMinimum row N Y W ≤ 8}
    (∫⁻ Y in A, ENNReal.ofReal
        (‖rieszKernel α Y‖ * (|switchMinimizer row N Y W| / B + ρ⁻¹))) ≤
      ENNReal.ofReal ((2 / ‖W‖ + ρ⁻¹) * (4 * Real.pi * (2 * B) ^ (3 - α) / (3 - α))) +
        ∑ k ∈ Finset.range n,
          let R := 2 ^ (k + 1) * B
          ENNReal.ofReal ((16200 * B ^ 2 * R) *
            (R ^ (-α) * ((2 * R / ‖W‖) / B + ρ⁻¹))) := by
  let B := predictionRadius row N (signB row N) W
  let ρ := predictionRho row N (signB row N) W
  let R (k : ℕ) := (2 : ℝ) ^ (k + 1) * B
  let G (k : ℕ) := {Y : Pos | ‖Y‖ < R k ∧ switchMinimum row N Y W ≤ 8}
  let F (Y : Pos) := ENNReal.ofReal
    (‖rieszKernel α Y‖ * (|switchMinimizer row N Y W| / B + ρ⁻¹))
  let M (k : ℕ) := ENNReal.ofReal ((16200 * B ^ 2 * R k) *
    ((R k) ^ (-α) * ((2 * R k / ‖W‖) / B + ρ⁻¹)))
  let I := ENNReal.ofReal ((2 / ‖W‖ + ρ⁻¹) *
    (4 * Real.pi * (2 * B) ^ (3 - α) / (3 - α)))
  change (∫⁻ Y in G n, F Y) ≤ I + ∑ k ∈ Finset.range n, M k
  have hB : 0 < B := predictionRadius_pos row hN (swi_signB_pos row hN) W
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    refine (lintegral_mono_set (t := Metric.ball (0 : Pos) (2 * B)) ?_).trans
      (cut_switch_near_ball hα3 row hN hW)
    intro Y hY
    exact Metric.mem_ball.mpr (by simpa [R, dist_zero_right] using hY.1)
  | succ k ih =>
    let E := {Y : Pos | ‖Y‖ ∈ Icc (R k) (2 * R k) ∧ switchMinimum row N Y W ≤ 8}
    have hEq : R (k + 1) = 2 * R k := by dsimp [R]; rw [pow_succ]; ring
    have hSub : G (k + 1) ⊆ G k ∪ E := by
      intro Y hY
      by_cases hy : ‖Y‖ < R k
      · exact Or.inl ⟨hy, hY.2⟩
      · have hy' : ‖Y‖ < R (k + 1) := hY.1
        rw [hEq] at hy'
        exact Or.inr ⟨⟨le_of_not_gt hy, hy'.le⟩, hY.2⟩
    have hR : 0 < R k := by dsimp [R]; positivity
    have hBR : B ≤ R k := by
      dsimp [R]
      exact le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    calc
      _ ≤ ∫⁻ Y in G k ∪ E, F Y := lintegral_mono_set hSub
      _ ≤ (∫⁻ Y in G k, F Y) + ∫⁻ Y in E, F Y := lintegral_union_le _ _ _
      _ ≤ (I + ∑ j ∈ Finset.range k, M j) + M k :=
        add_le_add ih (cut_switch_outer_shell hα row hN hW hR hBR)
      _ = _ := by rw [Finset.sum_range_succ, add_assoc]

end RieszChaos.ProofsB
