module
public import RepulsiveChaos.Setting.Basic

@[expose] public section
namespace RepulsiveChaos.ScoreSplit

/-- (SC15) The scales for `N ≥ 1`, `0 ≤ δ ≤ 1/100`: `0 < c`, `0 < W`, `W ≤ 1`, `c/W ≤ 1`, `blockH N ≤ 1`. -/
theorem scales_le_one (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/100) (N : ℕ) (hN : 1 ≤ N) :
    0 < coreRadius δ N ∧ 0 < bumpW δ N ∧ bumpW δ N ≤ 1 ∧ coreRadius δ N / bumpW δ N ≤ 1 ∧ blockH N ≤ 1 := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hc : 0 < coreRadius δ N := Real.rpow_pos_of_pos hN0 _
  have hW : 0 < bumpW δ N := Real.rpow_pos_of_pos hN0 _
  have hW1 : bumpW δ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hcW : coreRadius δ N / bumpW δ N ≤ 1 := by
    unfold coreRadius bumpW
    rw [← Real.rpow_sub hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hH : blockH N ≤ 1 := by
    unfold blockH spacingD
    exact Real.sqrt_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num))
  exact ⟨hc, hW, hW1, hcW, hH⟩

end RepulsiveChaos.ScoreSplit
