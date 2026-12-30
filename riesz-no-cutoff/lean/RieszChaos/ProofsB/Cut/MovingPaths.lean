module

public import RieszChaos.ProofsB.Cut.MovingBase
public import RieszChaos.ProofsB.S4.S4Aux

@[expose] public section
namespace RieszChaos.ProofsB
open scoped ContDiff

set_option maxHeartbeats 450000 in
theorem cut_moving_background (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) (t : ℕ) (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      backgroundPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j t k p.1 p.2.2) := by
  induction t generalizing k with
  | zero => exact cut_moving_base D hf k
  | succ t ih =>
    by_cases hk : k = i ∨ k = j
    · simp only [backgroundPath, dite_eq_left hk]
      exact cut_moving_base D hf k
    simp only [backgroundPath, dite_eq_right hk]
    let l := if t + 1 = n then signBPrime D.row N else signB D.row N
    have hl : 0 < l := by
      unfold l
      split
      · exact signBPrime_pos' D.row hN
      · exact signB_pos' D.row hN
    refine cut_moving_update (fun r (x : ℝ × Config N) => ((N:ℝ)⁻¹) •
      ∑ a ∈ (predictionIndexSet i j).erase k, predictionQ D.α D.χ D.row N l
        (position (backgroundPath D.α D.χ D.row D.flow.Φ n x.1 N i j t k r x.2 -
          backgroundPath D.α D.χ D.row D.flow.Φ n x.1 N i j t a r x.2))
        (velocity (backgroundPath D.α D.χ D.row D.flow.Φ n x.1 N i j t k r x.2 -
          backgroundPath D.α D.χ D.row D.flow.Φ n x.1 N i j t a r x.2)))
      (fun x => x.2 k) ?_ ((contDiff_apply ℝ (fun _ : Fin N => Phase) k).comp contDiff_snd)
    simp only [Function.uncurry_def]
    refine (contDiff_const (c := (N:ℝ)⁻¹)).smul (ContDiff.sum fun a _ =>
      cut_moving_force D hN hl (ih k) (ih a))

set_option maxHeartbeats 450000 in
theorem cut_moving_tested (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j k : Fin N) (t : ℕ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      testedPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j k t p.1 p.2.2) := by
  induction t with
  | zero => exact cut_moving_base D hf k
  | succ t ih =>
    simp only [testedPath]
    refine cut_moving_update (fun r (x : ℝ × Config N) => ((N:ℝ)⁻¹) •
      ∑ a ∈ predictionIndexSet i j, predictionQ D.α D.χ D.row N (signB D.row N)
        (position (testedPath D.α D.χ D.row D.flow.Φ n x.1 N i j k t r x.2 -
          backgroundPath D.α D.χ D.row D.flow.Φ n x.1 N i j n a r x.2))
        (velocity (testedPath D.α D.χ D.row D.flow.Φ n x.1 N i j k t r x.2 -
          backgroundPath D.α D.χ D.row D.flow.Φ n x.1 N i j n a r x.2)))
      (fun x => x.2 k) ?_ ((contDiff_apply ℝ (fun _ : Fin N => Phase) k).comp contDiff_snd)
    simp only [Function.uncurry_def]
    refine (contDiff_const (c := (N:ℝ)⁻¹)).smul (ContDiff.sum fun a _ =>
      cut_moving_force D hN (signB_pos' D.row hN) ih (cut_moving_background D hf n hN i j n a))

theorem cut_moving_predicted (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (i j k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      predictedPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j k p.1 p.2.2) := by
  unfold predictedPath
  by_cases h : i ≠ j
  · simp only [dite_eq_left h]
    by_cases hi : k = i
    · simp only [dite_eq_left hi]
      exact cut_moving_tested D hf n hN i j i n
    simp only [dite_eq_right hi]
    by_cases hj : k = j
    · simp only [dite_eq_left hj]
      exact cut_moving_tested D hf n hN i j j n
    simp only [dite_eq_right hj]
    exact cut_moving_background D hf n hN i j n k
  simp only [dite_eq_right h]
  exact cut_moving_base D hf k

end RieszChaos.ProofsB
