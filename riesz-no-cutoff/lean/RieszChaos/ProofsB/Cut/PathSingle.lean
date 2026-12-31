module

public import RieszChaos.ProofsB.Cut.PathRepeated
public import RieszChaos.ProofsB.Cut.RowCases

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

theorem cut_path_single (D : CutTrial) (hamp : cut_path_amplitude_at D)
    (ht : cut_path_tail_at D) : cut_row_single_at D := by
  obtain ⟨_,_,H⟩ := cut_path_impulse_tail D hamp ht (show (0:ℝ) < 1 by norm_num) 32 1
  filter_upwards [H] with N H
  exact fun s hs n hn i j hij => (H s hs n hn i j hij).1

/-- With no attached switches, the repeated-edge estimate gives E1. -/
theorem cut_path_E1 (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) (hlip : cut_path_lip_at D)
    (hamp : cut_path_amplitude_at D) (ht : cut_path_tail_at D) :
  cut_uniform D (fun N => signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ)))
    fun n N s B => ∀ i j : Fin N, i ≠ j →
      let X := fun Z => (∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2
      Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B := by
  unfold cut_uniform
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro η hη
  obtain ⟨C,hC,H⟩ := cut_path_rep_complete D henv hloc hlip Empty
    (fun hδ P => cut_path_visit_square_tail D hamp ht hδ P) hη
  obtain ⟨_,_,HI⟩ := cut_path_impulse_tail D hamp ht (show (0:ℝ) < 1 by norm_num) 1 1
  refine ⟨C,hC,?_⟩
  filter_upwards [H,HI] with N H HI
  intro s hs i j hij X
  refine ⟨(HI s hs n hn i j hij).1,?_⟩
  let V : CutVisitLabels Empty i j :=
    ⟨hij,Empty.elim,(fun a => nomatch a),(fun a => nomatch a),(fun a => nomatch a),Empty.elim⟩
  have hv := H s hs n hn i j V (fun _ => 1) (by simp) (by simp [cut_tree_rep_switches])
  simpa [X,cut_triple_abs_visit,mul_assoc] using hv

end RieszChaos.ProofsB
