module

public import RieszChaos.ProofsB.Cut.CutPathMeas
public import RieszChaos.ProofsB.Sign.SignBasic

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- Joint measurability of the predicted multiplier for a measurable symbol. -/
theorem cut_meas_predictedSymbol {α T : ℝ} {f : ℝ → Phase → ℝ} {a : ℝ → Phase → Pos}
    (ha : Measurable (Function.uncurry a)) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    Measurable (fun p : (ℝ × Config N) × ℝ =>
      cutPredictedSymbol a χ row flow n p.1.1 i j p.2 p.1.2) := by
  let D := (ℝ × Config N) × ℝ
  let zi : D → Phase := fun p => predictedPath α χ row flow.Φ n p.1.1 N i j i p.2 p.1.2
  let zj : D → Phase := fun p => predictedPath α χ row flow.Φ n p.1.1 N i j j p.2 p.1.2
  have hzi : Measurable zi := (cut_meas_predictedPath hχ row flow.measurable n N i j i).comp measurable_swap
  have hzj : Measurable zj := (cut_meas_predictedPath hχ row flow.measurable n N i j j).comp measurable_swap
  have ht : Measurable (fun p : D => p.1.1 + p.2) :=
    (measurable_fst.comp measurable_fst).add measurable_snd
  have hai := ha.comp (ht.prodMk hzi)
  have haj := ha.comp (ht.prodMk hzj)
  have hpos := (measurable_fst.comp hzi).sub (measurable_fst.comp hzj)
  have hvel := (measurable_snd.comp hzi).sub (measurable_snd.comp hzj)
  have hF := (measurable_predictionForce (α := α) hχ row N hN).comp hpos
  have hW := signW_pos row hN
  have hcut : Measurable (fun p : D => χ (‖velocity (zi p) - velocity (zj p)‖ / signW row N)) := by
    simp_rw [← smoothExtend_eq_chi_of_nonneg hχ (div_nonneg (norm_nonneg _) hW.le)]
    exact (contDiff_smoothExtend hχ).continuous.measurable.comp (hvel.norm.div_const _)
  exact ((hai.sub haj).inner hF).mul (measurable_const.sub hcut)

end RieszChaos.ProofsB
