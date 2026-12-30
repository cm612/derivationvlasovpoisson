module

public import RieszChaos.ProofsB.Cut.CutRepeatAmplitude
public import RieszChaos.ProofsB.Cut.CutRepeatChart
public import RieszChaos.ProofsB.Cut.CutRepeatShellMean
public import RieszChaos.ProofsB.Cut.CutPathMeas

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory Function
open scoped ENNReal

/-- The first moment on a predicted shell from a fixed-offset chart bound
and a velocity envelope for the restricted law. -/
theorem cut_repeat_predicted_mean_conditional {α T : ℝ} {f : ℝ → Phase → ℝ}
    {a : ℝ → Phase → Pos} (hα : 0 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (hd : (row.d : ℝ) ≤ 2 - α)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (i j : Fin N)
    {μ : Measure (Config N)} [IsFiniteMeasure μ]
    {r V C Q : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hrV : 2 * r ≤ V) :
    let zi := fun u Z => predictedPath α χ row flow.Φ n s N i j i u Z
    let zj := fun u Z => predictedPath α χ row flow.Φ n s N i j j u Z
    let Y := fun u Z => position (zi u Z) - position (zj u Z)
    let W := fun u Z => velocity (zi u Z) - velocity (zj u Z)
    let h := signH row N
    let F := fun u Z =>
      if r ≤ ‖Y u Z‖ ∧ ‖Y u Z‖ ≤ 2 * r then |cutPredictedSymbol a χ row flow n s i j u Z| else 0
    Integrable (uncurry F) ((volume.restrict (Ioc 0 h)).prod μ) →
    (∀ u ∈ Ioc 0 h, μ.map (Y u) ≤ ENNReal.ofReal Q • (volume : Measure Pos)) →
    (∀ u ∈ Ioc 0 h, ∀ᵐ Z ∂μ, ‖W u Z‖ ≤ V) →
    (∀ u ∈ Ioc 0 h, ∀ z z', ‖a (s + u) z - a (s + u) z'‖ ≤ C * phaseDist z z') →
    ∫ Z, (∫ u in (0 : ℝ)..h, F u Z) ∂μ ≤
      (16 * C * V * Q * varSupW) * h * r ^ (1 + (row.d : ℝ)) := by
  intro zi zj Y W h F hF hchart hV ha
  let A := 2 * C * r ^ (-2 + (row.d : ℝ)) * V
  let B := fun u => {Z : Config N | ‖Y u Z‖ ≤ 2 * r}
  have hV0 : 0 ≤ V := by linarith
  have hz (u : ℝ) (k : Fin N) :
      Measurable (fun Z => predictedPath α χ row flow.Φ n s N i j k u Z) := by
    have hmap : Measurable (fun Z : Config N => (u, (s, Z))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hm := (cut_meas_predictedPath (α := α) hχ row flow.measurable n N i j k).comp hmap
    exact hm
  have hY (u : ℝ) : Measurable (Y u) := (measurable_fst.comp (hz u i)).sub (measurable_fst.comp (hz u j))
  have hm (u : ℝ) : MeasurableSet (B u) := measurableSet_le (hY u).norm measurable_const
  have hb (u : ℝ) (hu : u ∈ Ioc 0 h) : μ.real (B u) ≤ Q * varSupW * (2 * r) ^ 3 :=
    cut_repeat_chart_ball_conditional (hY u) hQ (by positivity) (hchart u hu)
  have hpt (u : ℝ) (hu : u ∈ Ioc 0 h) :
      ∀ᵐ Z ∂μ, 0 ≤ F u Z ∧ F u Z ≤ (B u).indicator (fun _ => A) Z := by
    filter_upwards [hV u hu] with Z hW
    by_cases hZ : r ≤ ‖Y u Z‖ ∧ ‖Y u Z‖ ≤ 2 * r
    · have hzB : Z ∈ B u := hZ.2
      rw [show F u Z = _ from ite_eq_left hZ, indicator_of_mem hzB]
      exact ⟨abs_nonneg _, cut_repeat_amplitude (a := a) hα hχ row hN hd flow n s i j u Z
        hr hr1 hC hZ.1 (hZ.2.trans hrV) hW (ha u hu)⟩
    · rw [show F u Z = 0 from ite_eq_right hZ]
      exact ⟨le_rfl, indicator_nonneg (fun _ _ => by dsimp [A]; positivity) Z⟩
  refine (cut_repeat_shell_mean_conditional (signH_pos row hN).le (show 0 ≤ A by dsimp [A]; positivity)
    (show 0 ≤ Q * varSupW * (2 * r) ^ 3 by positivity [varSupW_pos]) B
    (fun u _ => hm u) hF hb hpt).trans_eq ?_
  dsimp [A]
  rw [show (1 + (row.d : ℝ)) = (-2 + (row.d : ℝ)) + 3 by ring,
    Real.rpow_add hr (-2 + (row.d : ℝ)) 3, show r ^ (3 : ℝ) = r ^ (3 : ℕ) by norm_cast]
  ring

end RieszChaos.ProofsB
