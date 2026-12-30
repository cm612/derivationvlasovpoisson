module

public import RieszChaos.ProofsB.Cut.CutRepeatAmplitude
public import RieszChaos.ProofsB.Cut.CutRepeatVisitMass
public import RieszChaos.ProofsB.Cut.CutPathMeas

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace

/-- The deterministic cap for one predicted shell. The directional motion
and the two relative-size bounds are the good-event S5 inputs. -/
theorem cut_repeat_predicted_cap_conditional {α T : ℝ} {f : ℝ → Phase → ℝ}
    {a : ℝ → Phase → Pos} (hα : 0 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (hd : (row.d : ℝ) ≤ 2 - α)
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (i j : Fin N)
    (Z : Config N) {r U C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hU : 0 < U) (hrU : 2 * r ≤ 3 * U) (e : Pos) (he : ‖e‖ ≤ 1) :
    let zi := fun u => predictedPath α χ row flow.Φ n s N i j i u Z
    let zj := fun u => predictedPath α χ row flow.Φ n s N i j j u Z
    let Y := fun u => position (zi u) - position (zj u)
    let W := fun u => velocity (zi u) - velocity (zj u)
    let h := signH row N
    (∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
      U * (v - u) ≤ ⟪Y v, e⟫_ℝ - ⟪Y u, e⟫_ℝ) →
    (∀ u ∈ Ioc 0 h, r ≤ ‖Y u‖ → ‖Y u‖ ≤ 2 * r → ‖W u‖ ≤ 3 * U) →
    (∀ u ∈ Ioc 0 h, ∀ z z', ‖a (s + u) z - a (s + u) z'‖ ≤ C * phaseDist z z') →
    (∫ u in (0 : ℝ)..h,
      if r ≤ ‖Y u‖ ∧ ‖Y u‖ ≤ 2 * r then |cutPredictedSymbol a χ row flow n s i j u Z| else 0)
      ≤ 24 * C * r ^ (-1 + (row.d : ℝ)) := by
  intro zi zj Y W h hdir hW ha
  have hz (k : Fin N) : Measurable (fun u => predictedPath α χ row flow.Φ n s N i j k u Z) := by
    have hmap : Measurable (fun u : ℝ => (u, (s, Z))) :=
      measurable_id.prodMk measurable_const
    have hm := (cut_meas_predictedPath (α := α) hχ row flow.measurable n N i j k).comp hmap
    exact hm
  have hY : Measurable Y := (measurable_fst.comp (hz i)).sub (measurable_fst.comp (hz j))
  let K := 6 * C * r ^ (-2 + (row.d : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let L := fun u =>
    if r ≤ ‖Y u‖ ∧ ‖Y u‖ ≤ 2 * r then cutPredictedSymbol a χ row flow n s i j u Z else 0
  have hpt (u : ℝ) (hu : u ∈ Ioc 0 h) :
      |L u| ≤ if ‖Y u‖ ≤ 2 * r then K * U else 0 := by
    by_cases huv : r ≤ ‖Y u‖ ∧ ‖Y u‖ ≤ 2 * r
    · rw [show L u = _ from ite_eq_left huv, ite_eq_left huv.2]
      refine (cut_repeat_amplitude (a := a) hα hχ row hN hd flow n s i j u Z hr hr1 hC
        huv.1 (huv.2.trans hrU) (hW u hu huv.1 huv.2) (ha u hu)).trans_eq ?_
      dsimp [K]
      ring
    · rw [show L u = 0 from ite_eq_right huv, abs_zero]
      split <;> positivity
  have hm := cut_repeat_visit_mass_conditional hY.norm (signH_pos row hN).le
    (show 0 < 2 * r by positivity) hU hK e he hdir hpt
  have heq : (fun u => |L u|) = fun u =>
      if r ≤ ‖Y u‖ ∧ ‖Y u‖ ≤ 2 * r then |cutPredictedSymbol a χ row flow n s i j u Z| else 0 := by
    funext u
    dsimp [L]
    split <;> simp
  rw [heq] at hm
  refine hm.trans_eq ?_
  dsimp [K]
  rw [show (-1 + (row.d : ℝ)) = (-2 + (row.d : ℝ)) + 1 by ring,
    Real.rpow_add hr (-2 + (row.d : ℝ)) 1, Real.rpow_one]
  ring

end RieszChaos.ProofsB
