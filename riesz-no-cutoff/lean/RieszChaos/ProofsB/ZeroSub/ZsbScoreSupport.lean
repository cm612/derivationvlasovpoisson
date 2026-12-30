module

public import RieszChaos.ProofsB.ZeroSub.ZsbScoreMix

/-! # Uniform time estimate for the score difference on each positive trajectory -/
@[expose] public section

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase}

theorem zsb_score_support (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (z : Phase) (hz : 0 < f 0 z) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ profileTimeInterval T,
      ‖velocityScore f t (Φ t 0 z)‖ ≤ A ∧ ∀ N : ℕ, 1 ≤ N →
        ‖velocityScore (zsbF hα hf g N) t (Φ t 0 z) - velocityScore f t (Φ t 0 z)‖ ≤
          zovEta N * B := by
  obtain ⟨D⟩ := FlatM4.exists_vlasovFrame_rich hf hα
  obtain ⟨C,hC,hf'⟩ := FlatM4.flat_score_bound hf hα D
  obtain ⟨K,hK,hg'⟩ := zsb_g_score hα hf hg
  let A := C * f 0 z ^ (-(1/4 : ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  have hgz := hg.pos z
  refine ⟨A, g z * (K+A) / (f 0 z / 2), hA, by positivity, fun t ht => ?_⟩
  have hs := hf' t ht (Φ t 0 z)
  rw [zsb_density_eq hα hf hΦ ht] at hs
  refine ⟨hs, fun N hN => ?_⟩
  have hp := zovEta_pos hN
  have hg0 : zlgG hα hf g t (Φ t 0 z) = g z := by
    have h0 := FlatM4.pr_zero_mem_interval hf
    unfold zlgG
    rw [zsb_frame_eq hα hf hΦ h0 ht, (zlgPhi_spec hα hf).1.inverse h0 ht]
  have hlow : f 0 z / 2 ≤ zsbF hα hf g N t (Φ t 0 z) := by
    unfold zsbF zlgF
    rw [hg0, zsb_density_eq hα hf hΦ ht]
    nlinarith [zovEta_le_half N]
  have hpos : 0 < zsbF hα hf g N t (Φ t 0 z) := (half_pos hz).trans_le hlow
  have he := congrArg norm (zsb_score_mix hα hf hg hN ht (Φ t 0 z))
  rw [norm_smul, norm_smul, hg0, Real.norm_of_nonneg hpos.le,
    Real.norm_of_nonneg (mul_pos hp hgz).le] at he
  rw [← mul_div_assoc, le_div_iff₀ (half_pos hz), mul_comm _ (f 0 z / 2)]
  refine (mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans ?_
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hg' t ht _) hs))
    (mul_pos hp hgz).le

#print axioms zsb_score_support

end RieszChaos.ProofsB
