module
public import RieszChaos.ProofsB.Cut.PathPicard
public import RieszChaos.ProofsB.Cut.PathPosition

public import RieszChaos.ProofsB.Cut.ChartPicard
public import RieszChaos.ProofsB.Cut.RepRowChartApply
public import RieszChaos.ProofsB.Cut.TreeMetricChart

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory S7

set_option maxHeartbeats 460000 in
/-- The actual predicted position has a Lipschitz inverse on each good
spatial fibre. Only the two endpoint configurations must be good. -/
theorem cut_path_inverse {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : SgcPath α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) ≤ 2-α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
    ∀ (i j : Fin N) (Z W : Config N), i ≠ j →
    PredictionGoodRow 1 α T f χ row flow s N Z →
    PredictionGoodRow 1 α T f χ row flow s N W →
    (∀ k ∈ predictionIndexSet i j, Z k = W k) → velocity (Z j) = velocity (W j) →
    ∀ u ∈ Icc 0 (signH row N),
    let X := fun A => position (predictedPath α χ row flow.Φ n s N i j j u A)
    ‖position (Z j) - position (W j)‖ ≤ 4 * ‖X Z - X W‖ := by
  filter_upwards [cut_path_picard flow hα hf hχ hrow hd,
    cut_swc_sgc_all_closeness_row flow hα hf hχ hrow hd,
    cut_path_position_increment flow hf row hrow,cut_chart_radius row hrow 1,
    eventually_ge_atTop (1:ℕ)] with N hl he hi hr hn
  intro s hs n hpos i j Z W hij hz hw hfix hv u hu X
  let x := position (Z j) - position (W j)
  let b := signBPrime row N
  let h := signH row N
  let e := 2 * (signB row N / b) * predictionTarget row N 0
  let I := fun A : Config N => position (independentPath flow.Φ s u (A j))
  have hb : 0 < b := lengthScale_pos _ hn
  have hh : 0 < h := lengthScale_pos _ hn
  have ha (A : Config N) (hA : PredictionGoodRow 1 α T f χ row flow s N A) :
      ‖X A - I A‖ ≤ e * b := by
    have H := ((he s hs n hpos i j A hij hA).1 j (Or.inr rfl) n le_rfl).1 u hu
    have hp := (div_le_iff₀ hb).mp ((position_norm_div_le_norm_scalePhase hb hh _).trans H)
    simpa [X,I,predictedPath,hij,hij.symm,e,b,position] using hp
  have hdist := norm_le_norm_sub_add x (X Z - X W)
  rw [norm_sub_rev x] at hdist
  change ‖x‖ ≤ _
  by_cases hx : ‖x‖ ≤ b
  · have hl' : ‖X Z - X W - x‖ ≤ ‖x‖ / 2 := by
      simpa [X,predictedPath,hij,hij.symm,x] using hl s hs n hpos i j Z W hij hz hw hfix hv hx u hu
    linarith only [hl',hdist,norm_nonneg x]
  · have hi' : ‖I Z - I W - x‖ ≤ (1/2:ℝ) * ‖x‖ := hi s hs u hu _ _ hv
    have hdiff : ‖X Z - X W - x‖ ≤ e * b + e * b + (1/2:ℝ) * ‖x‖ := by
      rw [show X Z - X W - x = (X Z - I Z - (X W - I W)) + (I Z - I W - x) by abel]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (ha Z hz) (ha W hw))) hi')
    have hsmall : 4 * e ≤ 1/2 := hr.2.1
    linarith only [hdist,hdiff,not_le.mp hx,mul_le_mul_of_nonneg_right hsmall hb.le]

end RieszChaos.ProofsB
