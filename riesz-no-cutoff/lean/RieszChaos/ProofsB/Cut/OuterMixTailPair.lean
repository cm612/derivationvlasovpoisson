module
public import RieszChaos.ProofsB.Cut.OuterMixSlices

public import RieszChaos.ProofsB.Cut.OuterMixForce
public import RieszChaos.ProofsB.Cut.OuterMixTailCenter
public import RieszChaos.ProofsB.Cut.OuterMixTailSquare
public import RieszChaos.ProofsB.Cut.CoulMixturePairNorm

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

noncomputable def cut_outer_tail_pair (D : CutTrial) (N : ℕ) (a r s : ℝ) (z w : Phase) :=
  ⟪cut_outer_tail_score (r^40) (D.F N) s z,
    cut_outer_mix_force D N a r s (position z) (position w)⟫_ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 780000 in
theorem cut_outer_tail_pair_center (D : CutTrial) (hα : D.α ≤ 2)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha' : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hn : 1 ≤ N) {s : ℝ} (hs : s ∈ profileTimeInterval D.T)
    {a r : ℝ} (ha : 0 < a) (har : a ≤ r) (hra : r ≤ 2*a) (hr : r ≤ 1) :
    let K := cut_outer_tail_pair D N a r s
    Measurable (Function.uncurry K) ∧ IsSeparatelyCentredKernel (vlasovMeasure (D.F N) s) K ∧
    (∃ C : ℝ, ∀ z w, |K z w| ≤ C) ∧
    (∀ z w, |K z w| ≤ ‖cut_outer_tail_score (r^40) (D.F N) s z‖ * (16/r^2)) := by
  intro K
  let F := cut_outer_mix_force D N a r s
  let J := cut_outer_tail_score (r^40) (D.F N) s
  have ht := hs
  obtain ⟨A,hA,hcd,hpos,hgrad,hd₂⟩ := cut_mix_slice_ratios D hm N hn s ht
  obtain ⟨hFm,hFb,hFi⟩ := cut_outer_mix_force_data D hα hn hs (fun z => (hpos z).le) ha har hra hr
  have hJ := cut_outer_tail_meas D ha' hn ht (r^40)
  have hp := ha.trans_le har
  have hc : 0 < r^40 := by positivity
  have hK (z w : Phase) : |K z w| ≤ ‖J z‖ * (16/r^2) :=
    (abs_real_inner_le_norm (J z) (F (position z) (position w))).trans (mul_le_mul_of_nonneg_left (hFb (position z) (position w)) (norm_nonneg (J z)))
  have hM := cut_outer_inner_meas (F:=F) hFm
  refine ⟨hM.2 J hJ,⟨fun z => (cut_outer_inner_center (F:=F) J hFi z).2,?_⟩,?_,hK⟩
  · intro w
    let G := fun x => F x (position w)
    have hG : Measurable G := hM.1 (position w)
    obtain ⟨B,hB,H⟩ := cut_mix_density_bracket D hm 8
    have hF (z : Phase) : ‖D.F N s z‖ ≤ B*japaneseBracket z^(-(8:ℝ)) := by
      rw [Real.norm_of_nonneg (hpos z).le]
      exact (H N s ht z).2
    have hD (z : Phase) : ‖fderiv ℝ (D.F N s) z‖ ≤ (A*B)*japaneseBracket z^(-(8:ℝ)) := by
      rw [mul_assoc]
      exact (hgrad z).trans (mul_le_mul_of_nonneg_left (H N s ht z).2 hA)
    exact cut_outer_tail_centring hc hcd hpos hB (mul_nonneg hA hB) hF hD hG
      (pr_bounded_weight_integrable hG (M := 16/r^2) fun x => hFb x (position w))
  · have HL := (cut_mix_score_from_ratios hcd hpos hA hgrad hd₂).1
    refine ⟨A*(16/r^2),fun z w => (hK z w).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    have hf := hpos z
    unfold J cut_outer_tail_score
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))).trans (HL z)

end RieszChaos.ProofsB
