module
public import RieszChaos.ProofsB.Cut.PathRepComplete
public import RieszChaos.ProofsB.Cut.PathRepeatTail

public import RieszChaos.ProofsB.Cut.TreeRepMarked
public import RieszChaos.ProofsB.Cut.TrpVisitProduct
public import RieszChaos.ProofsB.Cut.TrpForestInputs
public import RieszChaos.ProofsB.Cut.TriTailSplit

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace

theorem cut_path_repeated_of_tail (D : CutTrial) (henv : cut_path_envelope_at D) (hloc : cut_path_local_at D)
    (hlip : cut_path_lip_at D)
    (HTail : cut_tree_repeat_tail_at D) :
    cut_tree_repeated_at D := by
  unfold cut_tree_repeated_at cut_uniform
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  obtain ⟨C,hC,H₃⟩ := cut_path_rep_complete D henv hloc hlip (Fin 1) HTail hη
  obtain ⟨K,hK,H₄⟩ := cut_path_rep_complete D henv hloc hlip (Fin 2) HTail hη
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [H₃,H₄,eventually_ge_atTop (1:ℕ)] with N H₃ H₄ hN
  intro s hs a b hab j hc μ S
  let W := fun Z => S a Z * S b Z
  have hW (Z) : 0 ≤ W Z ∧ W Z ≤ 1 := by
    have ha := cut_triple_switch_le_one D.row N (Z a.i) (Z a.k)
    have hb := cut_triple_switch_le_one D.row N (Z b.i) (Z b.k)
    exact ⟨mul_nonneg ha.1 hb.1,mul_le_one₀ ha.2 hb.1 hb.2⟩
  have hM : 0 ≤ signM D.row N := by unfold signM signm signB lengthScale; positivity
  have hh := (signH_pos D.row hN).le
  have hR := (signRstar_pos D.row hN).le
  have hNη : 0 ≤ (N:ℝ)^η := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hW' (Z) : ENNReal.ofReal (W Z) = ENNReal.ofReal (S a Z) * ENNReal.ofReal (S b Z) :=
    ENNReal.ofReal_mul (cut_triple_switch_le_one D.row N _ _).1
  simp only [mul_one]
  rw [show (fun Z => (cut_triple_abs_visit D n N s a.i a.j Z)^2 * S a Z * S b Z) =
      (fun Z => (cut_triple_abs_visit D n N s a.i a.j Z)^2 * W Z) from
      funext (fun Z => mul_assoc _ _ _)]
  rcases hc with hc | hc
  · obtain ⟨V,HV⟩ := cut_triple_three_visit_product D.row a b
    have h := H₃ s hs n hn a.i a.j V W hW (fun Z => (hW' Z).trans_le (HV Z))
    refine h.trans ?_
    simp only [Fintype.card_fin, hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hK) hNη) hh) (Real.rpow_nonneg hR _)) (pow_nonneg hM _)
  · obtain ⟨V,HV⟩ := cut_triple_four_visit_product D.row a b hc hab
    have h := H₄ s hs n hn a.i a.j V W hW (fun Z => ((hW' Z).trans (HV Z)).le)
    refine h.trans ?_
    simp only [Fintype.card_fin, hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC) hNη) hh) (Real.rpow_nonneg hR _)) (pow_nonneg hM _)

end RieszChaos.ProofsB
