module

public import RieszChaos.ProofsB.Cut.VisitLate
public import RieszChaos.ProofsB.Cut.VisitIntegral
public import RieszChaos.ProofsB.Cut.TrpMixture
public import RieszChaos.ProofsB.S11Scale

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set

/-- Tree with the prediction as seed and two different outside labels. -/
def cut_visit_tree : Prop := ∀ D : CutTrial,
  cut_uniform D (fun N => signRstar D.row N ^ (1 + (D.row.d : ℝ)) * signM D.row N ^ 2)
    fun n N s B => ∀ i j : Fin N, i < j →
    ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
    ∀ k ∈ predictionIndexSet i j, ∀ l ∈ predictionIndexSet i j, k ≠ l →
      (∫ Z, |cut_raw D n N s i j u Z| * cut_twoVisitBlock D.row i j k l Z
        ∂productLaw (D.F N) s N) ≤ B

set_option maxHeartbeats 500000 in
theorem cut_visit_normalize (r : ScalesRow) {N : ℕ} (hn : 1 ≤ N) (K : ℝ) :
    ((N : ℝ) * signm r N)⁻¹ * ((N : ℝ)^2 * signH r N *
      (N * ((N : ℝ) * (K * (signRstar r N ^ (1 + (r.d : ℝ)) * signM r N ^ 2)) +
      2 * (K / 2 * cut_tri_scale r N * signRstar r N ^ (1 + (r.d : ℝ)) * signM r N)))) =
      K * cut_two_scale r N := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < signm r N := lengthScale_pos _ hn
  unfold cut_two_scale signM
  dsimp only
  field_simp

set_option maxHeartbeats 680000 in
/-- Only the late window of E2 enters, with both offsets chosen equal. -/
theorem cut_visit_assembly (ht : cut_visit_tree) (hd : cut_E2) : cut_E4 := by
  intro D
  unfold cut_uniform
  filter_upwards [ht D, hd D] with n htree htri
  intro η hη
  obtain ⟨C,hC,H⟩ := htree η hη
  obtain ⟨A,hA,G⟩ := htri η hη
  refine ⟨C+2*A,by positivity,?_⟩
  filter_upwards [H,G,eventually_ge_atTop (1:ℕ),S11.eventually_forty_m_le_h D.row D.hrow]
    with N hN gN hn h40
  intro s hs
  have hm : 0 < signm D.row N := lengthScale_pos _ hn
  have hr : 0 < signRstar D.row N := lengthScale_pos _ hn
  have hM : 0 ≤ signM D.row N := by unfold signM; positivity
  have hd₀ := cut_visit_tri_nonneg D.row hn
  let K := (C+2*A)*(N:ℝ)^η
  let R := signRstar D.row N ^ (1+(D.row.d:ℝ))
  let X := K * (R * signM D.row N ^ 2)
  let Y := K / 2 * cut_tri_scale D.row N * R * signM D.row N
  have hX : 0 ≤ X := by unfold X K R; positivity
  have hY : 0 ≤ Y := by unfold Y K R; positivity
  rw [← cut_visit_normalize D.row hn]
  refine mul_le_mul_of_nonneg_left (cut_visit_late_bound _ (by positivity) (by linarith)
    (B := N * ((N : ℝ) * X + 2 * Y)) (by positivity) ?_) (by positivity)
  intro i j hij u hu
  have hmL : Measurable (cut_raw D n N s i j u) := by
    have hc := cut_triple_raw_measurable D n N s hn
      (cut_triple_symbol_continuous D N hn).measurable i j
    have hp : Measurable (fun z : Config N => (z,u)) := measurable_id.prodMk measurable_const
    simpa only [Function.comp_def] using hc.comp hp
  refine cut_visit_pair_le D.row hn i j _ _ hmL hX hY ?_ ?_
  · intro k hk l hl hkl
    refine (hN s hs i j hij u hu k hk l hl hkl).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
      (by positivity)
  · intro k hk
    refine (gN s hs i j k hij.ne hk u hu u hu).2.2.trans ?_
    have hle : A * (N : ℝ)^η ≤ K / 2 := by
      unfold K
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
      nlinarith [show 0 ≤ C * (N : ℝ)^η by positivity]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle hd₀) (by positivity)) hM

end RieszChaos.ProofsB
