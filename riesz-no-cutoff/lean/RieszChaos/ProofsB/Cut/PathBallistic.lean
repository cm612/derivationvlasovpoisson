module

public import RieszChaos.ProofsB.Cut.PathRelative

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

theorem cut_path_mvt {X : ℝ → Pos} {V : ℝ → Pos} {u M : ℝ}
    (hu : 0 ≤ u) (hm : 0 ≤ M)
    (hd : ∀ t ∈ Icc 0 u, HasDerivWithinAt X (V t) (Icc 0 u) t)
    (hb : ∀ t ∈ Icc 0 u, ‖V t‖ ≤ M) (t : ℝ) (ht : t ∈ Icc 0 u) :
    ‖X t - X 0‖ ≤ M * u := by
  have h := (convex_Icc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hu) ht
  rw [sub_zero,Real.norm_of_nonneg ht.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2 hm)

/- Integrate the relative equations twice. First bound the free flight,
then the velocity error, then its position integral. -/
set_option maxHeartbeats 650000 in
theorem cut_path_independent_remainder {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SgcPath α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 ≤ T) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z z' : Phase,
      ‖(position (independentPath Φ s u z) - position (independentPath Φ s u z')) -
        (position z - position z' + u • (velocity z - velocity z'))‖ ≤
        K * (u ^ 2 * ‖position z - position z'‖ + u ^ 3 * ‖velocity z - velocity z'‖) := by
  obtain ⟨K,hK,hL⟩ := cut_path_lipschitz hf
  obtain ⟨L,hL₀,hE⟩ := cut_path_field_lip hf
  have hK₀ := zero_le_one.trans hK
  refine ⟨L * (1 + Real.exp K),by positivity,?_⟩
  intro s hs u hu z z'
  let X := s2RelPos Φ s z z'
  let V := s2RelVel Φ s z z'
  let A := fun t => rieszField α f (s+t) (position (Φ (s+t) s z)) -
    rieszField α f (s+t) (position (Φ (s+t) s z'))
  have h0 := hu.1
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have ht (t : ℝ) (h : t ∈ Icc 0 u) : s+t ∈ profileTimeInterval T :=
    ⟨by linarith [h.1,hs.1],by linarith [h.2,hs.2,hu.2]⟩
  obtain ⟨hx,hv⟩ := cut_path_rel_deriv hΦ h0 hs' (ht u (right_mem_Icc.mpr h0)) z z'
  have hx0 : X 0 = position z - position z' := by simp [X,s2RelPos,hΦ.identity s hs']
  have hv0 : V 0 = velocity z - velocity z' := by simp [V,s2RelVel,hΦ.identity s hs']
  let P := ‖X 0‖
  let W := ‖V 0‖
  have hp : 0 ≤ P := norm_nonneg _
  have hw : 0 ≤ W := norm_nonneg _
  have hvb (t) (h : t ∈ Icc 0 u) : ‖V t‖ ≤ Real.exp K * (P+W) := by
    have H := S5TwoPreimage.norm_independentPath_sub_le_exp hΦ hs hT h0 hu.2 hK₀ hL z z' t h
    have h₁ := Real.exp_le_exp.mpr (mul_le_of_le_one_right hK₀ (h.2.trans hu.2))
    have h₂ : ‖z-z'‖ ≤ P+W := by
      unfold P W
      rw [hx0,hv0]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact (le_max_right _ _).trans (H.trans (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)))
  let M := L * ((1 + Real.exp K) * (P + u * W))
  have hm : 0 ≤ M := by unfold M; positivity
  have hab (t) (h : t ∈ Icc 0 u) : ‖A t‖ ≤ M := by
    refine (hE _ (ht t h) _ _).trans (mul_le_mul_of_nonneg_left ?_ hL₀)
    have hg : ‖X t - X 0‖ ≤ Real.exp K * (P+W) * u :=
      cut_path_mvt h0 (by positivity) hx hvb t h
    change ‖X t‖ ≤ _
    have ht' : ‖X t‖ ≤ ‖X t-X 0‖ + P := norm_le_norm_sub_add _ _
    nlinarith only [ht',hg,mul_le_mul_of_nonneg_left hu.2
      (show 0 ≤ Real.exp K * P by positivity),mul_nonneg h0 hw]
  let Y := fun t => X t - t • V 0
  have hy (t) (h : t ∈ Icc 0 u) :
      HasDerivWithinAt Y (V t - V 0) (Icc 0 u) t := by
    have hd : HasDerivAt (fun r : ℝ => r • V 0) (V 0) t := by
      simpa using (hasDerivAt_id' t).smul_const (V 0)
    exact (hx t h).sub hd.hasDerivWithinAt
  have H := cut_path_mvt h0 (mul_nonneg hm h0) hy
    (fun t h => cut_path_mvt h0 hm hv hab t h) u (right_mem_Icc.mpr h0)
  have he : Y u - Y 0 = X u - (X 0 + u • V 0) := by simp [Y]; abel
  rw [he,hx0,hv0] at H
  refine H.trans_eq ?_
  unfold M P W
  rw [hx0,hv0]
  ring

end RieszChaos.ProofsB
