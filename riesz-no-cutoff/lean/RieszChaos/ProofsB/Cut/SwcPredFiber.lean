module

public import RieszChaos.ProofsB.Cut.SwcPred

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set S11 S7
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- Identify the (k_2) majorant of the actual prediction on a chosen fibre event,
with its symbol size at the two predicted endpoints kept explicit. -/
theorem cut_swc_pred_good_fiber (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : signA D.row N + 2 * signRstar D.row N ≤ 1)
    (s : ℝ) (i j : Fin N) (hij : i ≠ j) {u : ℝ} (hu : 0 ≤ u)
    (Z : Config N) {S : Set Phase} (z : Phase) (hgood : z ∈ S)
    {B : ℝ} (hB : 0 ≤ B) :
    let W := Function.update Z j z
    let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u W
    let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u W
    ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B →
    |cutEta D.χ D.row N u * cut_raw D n N s i j u W| ≤
      (4 * B) * S.indicator
        (fun w => let r := fiberRel D.α D.χ D.row D.flow n s N i j u Z w
          if r ≤ 2 * signRstar D.row N then
            (signA D.row N + r) ^ (-2 + (D.row.d : ℝ)) else 0) z := by
  classical
  intro W zi zj hsym
  have hFi := fiberTarget_eq (flow := D.flow) (χ := D.χ) (row := D.row)
    (n := n) (s := s) hij u Z z
  have hnorm : ‖position zi - position zj‖ =
      fiberRel D.α D.χ D.row D.flow n s N i j u Z z := by
    unfold fiberRel fiberX
    change ‖predictedPos D.α D.χ D.row D.flow n s N i j i u W -
      predictedPos D.α D.χ D.row D.flow n s N i j j u W‖ = _
    rw [hFi]
    exact norm_sub_rev ..
  have hk : truncKernel D.row N 2 (position zi - position zj) =
      S.indicator (fun w => let r := fiberRel D.α D.χ D.row D.flow n s N i j u Z w
        if r ≤ 2 * signRstar D.row N then
          (signA D.row N + r) ^ (-2 + (D.row.d : ℝ)) else 0) z := by
    rw [indicator_of_mem hgood]
    unfold truncKernel
    rw [hnorm]
    split_ifs with hr <;> simp [hr]
  exact (cut_swc_pred_k2 D n hN hsmall s i j hu W hB hsym).trans_eq
    (congrArg ((4 * B) * ·) hk)

end RieszChaos.ProofsB
