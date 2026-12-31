module

public import RieszChaos.ProofsB.Cut.CoulMixtureSmall
public import RieszChaos.ProofsB.Cut.MixFlat

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped InnerProductSpace

/-- Finite derivative ratios at every nonempty mixture particle number. -/
theorem cut_mix_slice_ratios (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∃ A : ℝ, 0 ≤ A ∧
      ContDiff ℝ 2 (D.F N t) ∧
      (∀ z, 0 < D.F N t z) ∧
      (∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ A*D.F N t z) ∧
      (∀ z, ‖iteratedFDeriv ℝ 2 (D.F N t) z‖ ≤ A*D.F N t z) := by
  let hf := cut_mix_flat D hm
  obtain ⟨G,hG,hF⟩ := cut_mix_canonical D hm
  obtain ⟨A₁,hA₁,hD₁⟩ := zlg_deriv D.hα hf hG (n := 1) one_pos
    (show 0 < (1:ℝ)/8 by norm_num) (by norm_num)
  obtain ⟨A₂,hA₂,hD₂⟩ := zlg_deriv D.hα hf hG (n := 2) two_pos
    (show 0 < (1:ℝ)/8 by norm_num) (by norm_num)
  intro N hN t ht
  let η := cut_mix_rate N
  let F := zlgF D.hα hf G η
  have hη := cut_mix_rate_mem hN
  let U := η^(-(2*((1:ℝ)/8)))
  have hU : 0 ≤ U := Real.rpow_nonneg hη.1.le _
  have hp (z : Phase) : 0 < F t z :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (hη.2.trans (by norm_num))) (hf.nonnegative t ht z))
      (mul_pos hη.1 (zlgG_pos D.hα hf hG t z))
  have hg : ContDiff ℝ 2 (D.g t) := (hf.schwartz.contDiff t ht).of_le (by norm_num)
  have hGc : ContDiff ℝ 2 (zlgG D.hα hf G t) :=
    (zlgG_contDiff D.hα hf hG ht).of_le (by norm_num)
  have hcd : ContDiff ℝ 2 (F t) := by
    unfold F zlgF
    exact (contDiff_const.mul hg).add (contDiff_const.mul hGc)
  rw [hF N t ht]
  refine ⟨(A₁+A₂)*U,by positivity,hcd,hp,?_,?_⟩
  · intro z
    rw [← norm_iteratedFDeriv_one]
    refine (hD₁ η hη t ht z).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU) (hp z).le
  · intro z
    refine (hD₂ η hη t ht z).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hU) (hp z).le

theorem cut_mix_centring (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) : cut_mix_centring_at D := by
  obtain ⟨B,hB,hdec⟩ := cut_mix_density_bracket D hm 8
  intro N hN s hs
  have ht := profileTimeInterval_subset hs
  obtain ⟨A,hA,hcd,hpos,hd₁,hd₂⟩ := cut_mix_slice_ratios D hm N hN s ht
  have hF (z : Phase) : ‖D.F N s z‖ ≤ B*japaneseBracket z^(-(8:ℝ)) := by
    rw [Real.norm_of_nonneg (hpos z).le]
    exact (hdec N s ht z).2
  have hD (z : Phase) : ‖fderiv ℝ (D.F N s) z‖ ≤ (A*B)*japaneseBracket z^(-(8:ℝ)) := by
    rw [mul_assoc]
    exact (hd₁ z).trans (mul_le_mul_of_nonneg_left (hdec N s ht z).2 hA)
  refine ⟨A,hA,(cut_mix_score_from_ratios hcd hpos hA hd₁ hd₂).1,?_⟩
  intro G hGm hG
  exact cut_velocity_centring_of_slice hcd hpos hB (mul_nonneg hA hB) hF hD hGm hG

end RieszChaos.ProofsB
