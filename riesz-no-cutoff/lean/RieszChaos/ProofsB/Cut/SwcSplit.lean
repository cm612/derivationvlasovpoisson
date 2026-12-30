module

public import RieszChaos.ProofsB.Cut.SwcSum
public import RieszChaos.ProofsB.Cut.SwcForce
public import RieszChaos.ProofsB.Cut.SwitchSecond

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory S11

/-- The predicted label other than the endpoint of this switch edge. -/
def cut_swc_omitted {N : ℕ} (i j : Fin N) (e : Fin N × Bool) : Fin N :=
  cut_twoVisitMark j i e.2

theorem cut_swc_edge_distinct {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {e : Fin N × Bool} (he : e ∈ cut_twoVisitFactors i j) :
    let l := cut_twoVisitMark i j e.2
    let q := cut_swc_omitted i j e
    l ≠ q ∧ l ≠ e.1 ∧ q ≠ e.1 := by
  intro l q
  have h := mem_predictionIndexSet.mp (Finset.mem_product.mp he).1
  rcases e with ⟨k, r⟩
  cases r
  · exact ⟨hij, h.1.symm, h.2.symm⟩
  · exact ⟨hij.symm, h.2.symm, h.1.symm⟩

/-- Factor shared by the two endpoint force discrepancies. The two endpoint
speed derivatives of the switch have equal norms. -/
noncomputable def cut_swc_edge_weight (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (i j : Fin N) (e : Fin N × Bool) (u : ℝ) (Z : Config N) : ℝ :=
  let l := cut_twoVisitMark i j e.2
  |cutEta D.χ D.row N u * cut_raw D n N s i j u Z| *
    ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z e.1)) (Z l).2‖

theorem cut_swc_edge_eq {D : CutTrial} {n N : ℕ} {s : ℝ} (i j : Fin N)
    (e : Fin N × Bool) (u : ℝ) (Z : Config N) :
    let l := cut_twoVisitMark i j e.2
    cut_swc_edge D n s i j e u Z =
      cut_swc_edge_weight D n s i j e u Z *
        (‖S10.predictionDelta D.α D.g s N Z l‖ +
          ‖S10.predictionDelta D.α D.g s N Z e.1‖) := by
  simp only [cut_swc_edge, cut_swc_edge_weight, cut_switch_second_velocity, norm_neg,
    S10.predictionDelta, mul_add, mul_assoc]

/-- Two fixed-mark forces and the two omitted-label bare forces, with the
actual E3 gate, prediction and switch derivative as the common weight. -/
theorem cut_swc_edge_split (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    {i j : Fin N} (hij : i ≠ j) {e : Fin N × Bool}
    (he : e ∈ cut_twoVisitFactors i j) (u : ℝ) (Z : Config N) :
    let l := cut_twoVisitMark i j e.2
    let k := e.1
    let q := cut_swc_omitted i j e
    let W := cut_swc_edge_weight D n s i j e u Z
    cut_swc_edge D n s i j e u Z ≤
      W * (‖predictionDeltaNoJ D.α D.g s N q Z l‖ +
        ‖predictionDeltaNoJ D.α D.g s N q Z k‖) +
      (N : ℝ)⁻¹ * (W * (‖rieszKernel D.α (position (Z l) - position (Z q))‖ +
        ‖rieszKernel D.α (position (Z k) - position (Z q))‖)) := by
  intro l k q W
  obtain ⟨hlq, hLK, hQK⟩ := cut_swc_edge_distinct hij he
  have hA (p : Fin N) (hp : p ≠ q) : ‖S10.predictionDelta D.α D.g s N Z p‖ ≤
      ‖predictionDeltaNoJ D.α D.g s N q Z p‖ +
        (N : ℝ)⁻¹ * ‖rieszKernel D.α (position (Z p) - position (Z q))‖ := by
    rw [predictionDelta_eq_noJ_add s N l q Z p hp]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, one_div, abs_of_nonneg (by positivity)]
  rw [cut_swc_edge_eq]
  have hW : 0 ≤ W := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (add_le_add (hA l hlq) (hA k hQK.symm)) hW).trans_eq ?_
  ring

end RieszChaos.ProofsB
