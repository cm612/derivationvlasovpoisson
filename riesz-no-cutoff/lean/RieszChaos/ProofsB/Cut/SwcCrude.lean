module

public import RieszChaos.ProofsB.Cut.SwcSplit
public import RieszChaos.ProofsB.Cut.SwcPred
public import RieszChaos.ProofsB.Cut.SwcWeighted

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set S11
open scoped BigOperators ENNReal

set_option maxHeartbeats 500000 in
/-- A pointwise bound for the actual switch edge which is valid outside
the good event. Polynomial symbol bounds can enter through B. -/
theorem cut_swc_edge_crude (D : CutTrial) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n N : ℕ), 1 ≤ N →
    signA D.row N + 2 * signRstar D.row N ≤ 1 →
    ∀ (s : ℝ) (i j : Fin N) (e : Fin N × Bool) {u : ℝ}, 0 ≤ u →
    ∀ (Z : Config N) {B E : ℝ}, 0 ≤ B → 0 ≤ E →
    (∀ x : Pos, ‖rieszField D.α D.g s x‖ ≤ E) →
    (let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
     let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
     ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B) →
    cut_swc_edge D n s i j e u Z ≤
      C * B * (1 + E) * (signm D.row N / signB D.row N) *
        (signA D.row N) ^ (-2 + (D.row.d : ℝ)) * (1 + ∑ p : Fin N, (‖velocity (Z p)‖ + ‖S10.newtonAccel D.α N Z p‖)) := by
  obtain ⟨A,hA,hder⟩ := cut_swc_velocity_support D.hχ D.row D.hrow
  refine ⟨8*A, by positivity, ?_⟩
  intro n N hN hsmall s i j e u hu Z B E hB hE hf hsym
  let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
  let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
  let y := position zi - position zj
  let l := cut_twoVisitMark i j e.2
  let k := e.1
  let a := signA D.row N
  let m := signm D.row N
  let b := signB D.row N
  let d : ℝ := D.row.d
  let H := (1 + ∑ p : Fin N, (‖velocity (Z p)‖ + ‖S10.newtonAccel D.α N Z p‖))
  let W := |cutEta D.χ D.row N u * cut_raw D n N s i j u Z|
  let G := ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z k)) (Z l).2‖
  have ha : 0 < a := signA_pos D.row hN
  have hm : 0 < m := signm_pos D.row hN
  have hb : 0 < b := signB_pos D.row hN
  have hd : -2 + d ≤ 0 := by linarith [predictionRow_d_lt_half D.hrow]
  have hK : truncKernel D.row N 2 y ≤ a ^ (-2 + d) := by
    unfold truncKernel
    split_ifs
    · rw [mul_one]
      exact Real.rpow_le_rpow_of_nonpos ha (le_add_of_nonneg_right (norm_nonneg _)) hd
    · simp
      positivity
  have hW : W ≤ 4 * B * a ^ (-2 + d) :=
    (cut_swc_pred_k2 D n hN hsmall s i j hu Z hB hsym).trans
      (mul_le_mul_of_nonneg_left hK (by positivity))
  have hS : switchS D.row N (Z l) (Z k) ≤ 1 := by unfold switchS; split_ifs <;> norm_num
  have hG : G ≤ A * (m / b) := (hder N hN _ _).trans
    (mul_le_of_le_one_right (by positivity) hS)
  have hH : 1 ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => by positivity)
  have hacc (p : Fin N) :
      ‖S10.predictionDelta D.α D.g s N Z p‖ ≤ (1 + E) * H := by
    have hp : ‖S10.newtonAccel D.α N Z p‖ ≤ H := by
      have hsum := Finset.single_le_sum
        (f := fun k : Fin N => ‖velocity (Z k)‖ + ‖S10.newtonAccel D.α N Z k‖)
        (fun k _ => by positivity) (Finset.mem_univ p)
      exact (le_add_of_nonneg_left (norm_nonneg (velocity (Z p)))).trans
        (hsum.trans (le_add_of_nonneg_left zero_le_one))
    exact (norm_sub_le _ _).trans ((add_le_add hp (hf (position (Z p)))).trans (by
      have hh := mul_le_mul_of_nonneg_left hH hE
      change E * 1 ≤ E * H at hh
      rw [mul_one] at hh
      rw [add_mul, one_mul]
      linarith only [hh]))
  rw [cut_swc_edge_eq]
  change (W * G) * (‖S10.predictionDelta D.α D.g s N Z l‖ +
    ‖S10.predictionDelta D.α D.g s N Z k‖) ≤ _
  refine (mul_le_mul (mul_le_mul hW hG (norm_nonneg _) (by positivity))
    (add_le_add (hacc l) (hacc k)) (by positivity) (by positivity)).trans_eq ?_
  ring

end RieszChaos.ProofsB
