module
public import RieszChaos.ProofsB.Cut.PathVisitGood
public import RieszChaos.ProofsB.Cut.PathVisitTail

public import RieszChaos.ProofsB.Cut.ForestVisitScore
public import RieszChaos.ProofsB.Cut.ForestVisitDiscard
public import RieszChaos.ProofsB.Cut.ForestSymbolLocal

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 680000 in
theorem cut_path_E4 (D : CutTrial) (henv : cut_path_envelope_at D) (hloc : cut_path_local_at D)
    (hamp : cut_path_amplitude_at D) (htail : cut_path_tail_at D) : cut_visit_at D := by
  unfold cut_visit_at cut_uniform
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  let τ := η/3
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨δ,hδ,hle,K,hK,hR⟩ := hloc hτ
  obtain ⟨A,hA,hG⟩ := cut_path_visit_good D henv hδ hle hK
  obtain ⟨B,hB,hT⟩ := cut_path_visit_tail D hamp htail hδ (cut_visit_power D.row)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hR,hG,hT,eventually_ge_atTop (1:ℕ)] with N hR hG hT hN
  intro s hs i j hij u hu k hk l hl hkl
  have hu' : u ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos _ hN).le).trans hu.1,hu.2⟩
  let G := cut_tri_good_marks D s N δ
  have hg := cut_path_marks_measurable D (cut_path_trial D) s hs N δ
  have hmain := hG s hs n hn i j hij.ne k hk l hl hkl u hu'
    (fun Z hz => hR s hs n hn i j Z hij.ne hz u hu')
  have htail := hT s hs n hn i j k l hij.ne u hu'
  have he : 3*τ = η := by unfold τ; ring
  rw [he] at hmain
  rw [cut_visit_power_eq D.row hN] at htail
  let Q := signRstar D.row N ^ (1 + (D.row.d:ℝ)) * signM D.row N ^ 2
  have hq : 0 ≤ Q := by
    have := signRstar_pos D.row hN
    unfold Q
    positivity
  let F := fun Z => |cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z
  have hpos (Z) : 0 ≤ F Z := mul_nonneg (abs_nonneg _) (cut_twoVisit_block_nonneg _ _ _ _ _ _)
  refine (cut_tri_tail_split _ G hg F hpos (A := A * (N:ℝ)^η * Q) (B := B * Q)
    (by positivity) (by positivity) hmain htail).trans ?_
  have hpow : 1 ≤ (N:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hN) hη.le
  have hmul := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hpow) hq
  rw [add_mul A B,add_mul]
  exact add_le_add le_rfl hmul

end RieszChaos.ProofsB
