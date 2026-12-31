module
public import RieszChaos.ProofsB.Cut.PathClose
public import RieszChaos.ProofsB.Cut.PathDirection

public import RieszChaos.ProofsB.Cut.RepRowScales
public import RieszChaos.ProofsB.Cut.RepPredDirection
public import RieszChaos.ProofsB.Cut.TriBallistic
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.S5.S5PositionFactor
public import RieszChaos.ProofsB.Cut.RepRowLocalScales

@[expose] public section

namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace

theorem cut_path_direction_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      let h := signH row N
      let Y := fun u => position (predictedPath α χ row flow.Φ n s N i j i u Z) -
        position (predictedPath α χ row flow.Φ n s N i j j u Z)
      let W := fun u => velocity (predictedPath α χ row flow.Φ n s N i j i u Z) -
        velocity (predictedPath α χ row flow.Φ n s N i j j u Z)
      ∀ t₀ ∈ Icc 0 h, ‖Y t₀‖ ≤ 2 * signRstar row N → signW row N ≤ ‖W t₀‖ →
        ∃ U ≥ signW row N / 4, ∃ e : Pos, ‖e‖ ≤ 1 ∧
          (∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
            U * (v - u) ≤ ⟪Y v, e⟫_ℝ - ⟪Y u, e⟫_ℝ) ∧
          (∀ u ∈ Icc 0 h, ‖W u‖ ≤ 3 * U) := by
  obtain ⟨L, hL, hfield⟩ := cut_path_field_lip hf
  filter_upwards [cut_path_repeat_predicted_closeness_row flow hα hf hχ hrow hd,
    cut_repeat_row_scales row hrow L, eventually_ge_atTop (1 : ℕ)] with N hclose hsmall hN
  intro s hs n hn i j Z hij hg h Y W t₀ ht₀ hY hW
  have hclose' := hclose s hs n hn i j Z hij hg
  have hscale : 2 * signRstar row N + 4 * signB row N * predictionTarget row N 0 ≤
      3 * signW row N / 4 := by
    linarith only [hsmall.2.1, hsmall.2.2.2]
  have hgeom := cut_path_direction_of_close hf hframe hχ hrow hN hs hn hij Z
    hL hfield hsmall.1 hsmall.2.2.1 hscale ht₀ hY hW (hclose' t₀ ht₀).1
    (fun u hu => (hclose' u hu).2)
  exact ⟨_, hgeom.1, hgeom.2⟩

end RieszChaos.ProofsB
