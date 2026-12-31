module
public import RieszChaos.ProofsB.SignCore.SgePathCoordinates
public import RieszChaos.ProofsB.Cut.SwcSgcCloseness
public import RieszChaos.ProofsB.Cut.RepRowChartScales

@[expose] public section
open Set Filter

namespace RieszChaos.ProofsB

theorem sge_path_pair_close {b h a₀ a₁ : ℝ} {P Q X Y : Phase}
    (hP : ‖scalePhase b h (P-X)‖ ≤ a₀) (hQ : ‖scalePhase b h (Q-Y)‖ ≤ a₁) :
    ‖scalePhase b h P - scalePhase b h Q - scalePhase b h (X-Y)‖ ≤ a₀+a₁ := by
  have he : scalePhase b h P - scalePhase b h Q - scalePhase b h (X-Y) =
      scalePhase b h (P-X) - scalePhase b h (Q-Y) := by simp only [scalePhase_sub]; abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add hP hQ)

/-- At each update the independent pair is close enough to use the same
force majorant. The tested updates use the final background at the coarse radius. -/
theorem sge_path_good_geometry {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2-α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
    ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      let b := signBPrime row N
      let h := signH row N
      let I := fun p q u => scalePhase b h (independentRel flow.Φ s u (Z p) (Z q))
      let A := fun t p u => scalePhase b h (backgroundPath α χ row flow.Φ n s N i j t p u Z)
      let P := fun t p u => scalePhase b h (testedPath α χ row flow.Φ n s N i j p t u Z)
      (∀ t < n, ∀ p q u, u ∈ Icc 0 h → ∃ ε : ℝ,
        ‖A t p u - A t q u - I p q u‖ ≤ ε ∧
        b * ε * (predictionP row + 1) ≤ (sgeBackgroundStep n t).radius row N / 2) ∧
      (∀ t < n, ∀ p : Fin N, p = i ∨ p = j → ∀ q u, u ∈ Icc 0 h → ∃ ε : ℝ,
        ‖P t p u - A n q u - I p q u‖ ≤ ε ∧
        b * ε * (predictionP row + 1) ≤ signB row N / 2) := by
  have hsmall : (0 : ℝ) * (predictionP row + 1) ≤ 1/16 := by norm_num
  filter_upwards [cut_swc_sgc_all_closeness_row flow hα hf hχ hrow hd,
    cut_repeat_chart_update_radii row hrow (le_refl (0:ℝ)) hsmall,
    eventually_ge_atTop (1:ℕ)] with N hall hr hN
  intro s hs n hn i j Z hij hgood b h I A P
  obtain ⟨htest, hcoarse, hfine⟩ := hall s hs n hn i j Z hij hgood
  let e₀ := 2 * (signB row N / b) * predictionTarget row N 0
  let e₁ := 2 * predictionTarget row N 1
  have hr₀ : b * (e₀+e₀) * (predictionP row + 1) ≤ b/2 := by
    convert hr.1 using 1 <;> dsimp [e₀,b] <;> ring
  have hr₁ : b * (e₀+e₀+e₁+e₁) * (predictionP row + 1) ≤ signB row N / 2 := by
    convert hr.2 using 1 <;> dsimp [e₀,e₁,b] <;> ring
  have hd₁ : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
  have hp : 0 ≤ predictionP row + 1 := by linarith [predictionP_pos_s1 hd₁]
  have he₀ : 0 ≤ e₀ :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (signB_pos' row hN).le
      (signBPrime_pos' row hN).le)) (predictionTarget_pos row hrow hN 0).le
  have he₁ : 0 ≤ e₁ := mul_nonneg (by norm_num) (predictionTarget_pos row hrow hN 1).le
  constructor
  · intro t ht p q u hu
    refine ⟨e₀+e₀, sge_path_pair_close ((hcoarse t ht).1 p u hu) ((hcoarse t ht).1 q u hu), ?_⟩
    by_cases hn : t+1 = n
    · simpa [sgeBackgroundStep, SgePathStep.radius, hn] using hr₀
    · simp only [sgeBackgroundStep, SgePathStep.radius, ite_eq_right hn]
      exact hr₀.trans (div_le_div_of_nonneg_right (signBPrime_le_signB_le_signH row hrow hN).1 (by norm_num))
  · intro t ht p hp' q u hu
    refine ⟨e₀+e₁, sge_path_pair_close ((htest p hp' t ht.le).1 u hu) (hfine.1 q u hu), ?_⟩
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (signBPrime_pos' row hN).le)
      hp).trans hr₁

#print axioms sge_path_pair_close
#print axioms sge_path_good_geometry

end RieszChaos.ProofsB
