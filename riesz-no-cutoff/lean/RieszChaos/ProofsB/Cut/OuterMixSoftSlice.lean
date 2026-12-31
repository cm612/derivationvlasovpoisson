module
public import RieszChaos.ProofsB.Cut.OuterMixScorePair
public import RieszChaos.ProofsB.Cut.OuterMixTailCenter
public import RieszChaos.ProofsB.Cut.OuterMixTailSquare
public import RieszChaos.ProofsB.Cut.DiscardSliceCentring

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

theorem cut_outer_score_split {c : ℝ} (hc : 0 < c) {f : ℝ → Phase → ℝ}
    {s : ℝ} {z : Phase} (hp : 0 < f s z) :
    cut_outer_soft_score c f s z + cut_outer_tail_score c f s z = velocityScore f s z := by
  unfold cut_outer_soft_score cut_outer_tail_score
  rw [← add_smul,← add_div,div_self (by positivity),one_smul]

set_option maxHeartbeats 680000 in
theorem cut_outer_soft_slice (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hn : 1 ≤ N)
    {s : ℝ} (hs : s ∈ profileTimeInterval D.T) {c : ℝ} (hc : 0 < c)
    {G : Pos → Pos} (hG : Measurable G) {M : ℝ} (hb : ∀ x, ‖G x‖ ≤ M) :
    let μ := vlasovMeasure (D.F N) s
    let U := fun z : Phase => ⟪cut_outer_soft_score c (D.F N) s z,G z.1⟫_ℝ
    Integrable U μ ∧ (∫ z, U z ∂μ) = 0 := by
  intro μ U
  let _ : IsProbabilityMeasure μ := D.prob N hn s hs
  obtain ⟨A,hA,hcd,hpos,hgrad,h₂⟩ := cut_mix_slice_ratios D hm N hn s hs
  have H := (cut_mix_score_from_ratios hcd hpos hA hgrad h₂).1
  have hi (v : Phase → Pos) (hv : Measurable v) (hv' : ∀ z, ‖v z‖ ≤ A) :
      Integrable (fun z : Phase => ⟪v z,G z.1⟫_ℝ) μ := by
    refine (integrable_const (A*M)).mono' (hv.inner (hG.comp measurable_fst)).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hv' z) (hb z.1) (norm_nonneg _) hA)
  have hsc := cut_mix_trial_score_meas D N hn hs
  rw [ha] at hsc
  have h1 := hi _ hsc H
  have h2 := hi _ (cut_outer_tail_meas D ha hn hs c) (by
    intro z
    have hf := hpos z
    unfold cut_outer_tail_score
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))).trans (H z))
  have he : U = fun z : Phase => ⟪velocityScore (D.F N) s z,G z.1⟫_ℝ -
      ⟪cut_outer_tail_score c (D.F N) s z,G z.1⟫_ℝ := by
    funext z
    rw [← inner_sub_left,← eq_sub_iff_add_eq.mpr (cut_outer_score_split hc (hpos z))]
  obtain ⟨B,hB,H'⟩ := cut_mix_density_bracket D hm 8
  have hF (z : Phase) : ‖D.F N s z‖ ≤ B*japaneseBracket z^(-(8:ℝ)) := by
    rw [Real.norm_of_nonneg (hpos z).le]
    exact (H' N s hs z).2
  have hD (z : Phase) : ‖fderiv ℝ (D.F N s) z‖ ≤ (A*B)*japaneseBracket z^(-(8:ℝ)) := by
    rw [mul_assoc]
    exact (hgrad z).trans (mul_le_mul_of_nonneg_left (H' N s hs z).2 hA)
  have hg := pr_bounded_weight_integrable hG hb
  rw [he]
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub h1 h2,cut_velocity_centring_of_slice hcd hpos hB (mul_nonneg hA hB) hF hD hG hg,
    cut_outer_tail_centring hc hcd hpos hB (mul_nonneg hA hB) hF hD hG hg,sub_zero]

end RieszChaos.ProofsB
