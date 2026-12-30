module

public import RieszChaos.ProofsB.Cut.ForestVisitGood
public import RieszChaos.ProofsB.Cut.ForestVisitTail
public import RieszChaos.ProofsB.Cut.RepOrdinaryRadial
public import RieszChaos.ProofsB.Cut.TriTailSplit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

def cut_visit_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => signRstar D.row N ^ (1 + (D.row.d : ℝ)) * signM D.row N ^ 2)
    fun n N s B => ∀ i j : Fin N, i < j →
    ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
    ∀ k ∈ predictionIndexSet i j, ∀ l ∈ predictionIndexSet i j, k ≠ l →
      (∫ Z, |cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z
        ∂productLaw (D.F N) s N) ≤ B

set_option maxHeartbeats 680000 in
theorem cut_visit_score (D : CutTrial) (hD : cut_is_score D) : cut_visit_at D := by
  have hf := hD.1.toBaseProfile
  unfold cut_visit_at cut_uniform
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  let δ := η/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hR⟩ := cut_repeat_ordinary_radial D hD hδ
  obtain ⟨A,hA,hG⟩ := cut_visit_good D hf hD.2.1 hδ le_rfl hK
  obtain ⟨B,hB,hT⟩ := cut_visit_tail D hD hδ (cut_visit_power D.row)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hR,hG,hT,eventually_ge_atTop (1:ℕ)] with N hR hG hT hN
  intro s hs i j hij u hu k hk l hl hkl
  have hu' : u ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos _ hN).le).trans hu.1,hu.2⟩
  let G := cut_tri_good_marks D s N δ
  have hg := cut_tri_good_marks_measurable D hf s hs N δ
  have hmain := hG s hs n hn i j hij.ne k hk l hl hkl u hu'
    (fun Z hz => hR s hs n hn i j Z hij.ne hz.1 (fun a => (hz.2 a).le) u hu')
  have htail := hT s hs n i j k l u hu'
  have he : 3*δ = η := by unfold δ; ring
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
