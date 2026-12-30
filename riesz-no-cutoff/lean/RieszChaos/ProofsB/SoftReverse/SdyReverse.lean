module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SdyRevData1
public import RieszChaos.ProofsB.SoftReverse.SdyRevFrame2

/-! # `sdy_reverse`: the reversed problem satisfies `SdyData` with the same constant (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdy_regRieszField_rev (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (t₀ : ℝ) (g : ℝ → Phase → ℝ) (t : ℝ)
    (x : Pos) :
    regularisedRieszField α χ R (sdyRevG t₀ g) t x = regularisedRieszField α χ R g (t₀ - t) x := by
  unfold regularisedRieszField
  simp only [sdy_spatialDensity_rev]

lemma sdy_rev_decay_eq (t₀ t : ℝ) (g : ℝ → Phase → ℝ) (k j : ℕ) (z : Phase) :
    japaneseBracket z ^ k * ‖iteratedFDeriv ℝ j (sdyRevG t₀ g t) z‖ =
      japaneseBracket (sdyFlip z) ^ k * ‖iteratedFDeriv ℝ j (g (t₀ - t)) (sdyFlip z)‖ := by
  rw [sdyFlip_japanese]
  congr 1
  exact LinearIsometryEquiv.norm_iteratedFDeriv_comp_right sdyFlipE (g (t₀ - t)) z j

/-- **The reversed problem.**  For `0 < t₀ ≤ T` the data `(sdyRevG t₀ g, sdyRevΦ t₀ Φ)` satisfy
`SdyData` on `[0,t₀]` with the same constant `C`. -/
theorem sdy_reverse {C d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (h : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    SdyData C d t₀ χ (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) where
  C_one := h.C_one
  d_pos := h.d_pos
  d_le := h.d_le
  T_pos := h0
  T_small := le_trans (mul_le_mul_of_nonneg_left ht (by linarith [h.C_one])) h.T_small
  cutoff := h.cutoff
  ker := h.ker
  ker_deriv := h.ker_deriv
  frame := sdy_rev_frame h.frame h0 ht
  classical := sdy_rev_classical h.classical h0 ht
  regularity := sdy_rev_regularity h.regularity h0 ht
  pos := fun t ht' z => h.pos (t₀ - t) (sdy_rev_mem h0 ht ht') (sdyFlip z)
  prob := fun t ht' => by
    rw [sdy_vlasovMeasure_rev]
    haveI := h.prob (t₀ - t) (sdy_rev_mem h0 ht ht')
    infer_instance
  decay := fun j hj t ht' z => by
    rw [sdy_rev_decay_eq]
    exact h.decay j hj (t₀ - t) (sdy_rev_mem h0 ht ht') (sdyFlip z)
  field := fun t ht' x => by
    rw [sdy_regRieszField_rev]
    exact h.field (t₀ - t) (sdy_rev_mem h0 ht ht') x
  field_lip := fun t ht' x y => by
    rw [sdy_regRieszField_rev, sdy_regRieszField_rev]
    exact h.field_lip (t₀ - t) (sdy_rev_mem h0 ht ht') x y
  score := fun t ht' z => by
    rw [sdy_velocityScore_rev, norm_neg]
    exact h.score (t₀ - t) (sdy_rev_mem h0 ht ht') (sdyFlip z)
  score_lip := fun t ht' z z' => by
    have hm := h.score_lip (t₀ - t) (sdy_rev_mem h0 ht ht') (sdyFlip z) (sdyFlip z')
    rw [sdy_velocityScore_rev, sdy_velocityScore_rev, neg_sub_neg, norm_sub_rev, ← sdyFlip_dist z z']
    exact hm
  flow_lip := fun t ht' s hs z z' => by
    have hm := h.flow_lip (t₀ - t) (sdy_rev_mem h0 ht ht') (t₀ - s) (sdy_rev_mem h0 ht hs)
      (sdyFlip z) (sdyFlip z')
    calc dist (sdyRevΦ t₀ Φ t s z) (sdyRevΦ t₀ Φ t s z')
        = dist (Φ (t₀ - t) (t₀ - s) (sdyFlip z)) (Φ (t₀ - t) (t₀ - s) (sdyFlip z')) :=
          sdyFlip_dist _ _
      _ ≤ C * dist (sdyFlip z) (sdyFlip z') := hm
      _ = C * dist z z' := by rw [sdyFlip_dist]
  taylor := fun t ht' s hs z z' => by
    have key := h.taylor (t₀ - t) (sdy_rev_mem h0 ht ht') (t₀ - s) (sdy_rev_mem h0 ht hs)
      (sdyFlip z) (sdyFlip z')
    have e3 : velocity (sdyFlip z) - velocity (sdyFlip z') = -(velocity z - velocity z') := by
      rw [sdyFlip_velocity, sdyFlip_velocity]
      abel
    have e4 : (t₀ - t) - (t₀ - s) = -(t - s) := by ring
    have e5 : ((t₀ - t) - (t₀ - s)) • (velocity (sdyFlip z) - velocity (sdyFlip z')) =
        (t - s) • (velocity z - velocity z') := by
      rw [e3, e4, smul_neg, neg_smul, neg_neg]
    have e6 : |(t₀ - t) - (t₀ - s)| ^ 2 = |t - s| ^ 2 := by
      rw [e4, abs_neg]
    have hin : (position (sdyRevΦ t₀ Φ t s z) - position (sdyRevΦ t₀ Φ t s z')) -
        (position z - position z') - (t - s) • (velocity z - velocity z') =
        (position (Φ (t₀ - t) (t₀ - s) (sdyFlip z)) -
          position (Φ (t₀ - t) (t₀ - s) (sdyFlip z'))) -
        (position (sdyFlip z) - position (sdyFlip z')) -
        ((t₀ - t) - (t₀ - s)) • (velocity (sdyFlip z) - velocity (sdyFlip z')) := by
      rw [e5]
      rfl
    rw [hin]
    refine key.trans (le_of_eq ?_)
    rw [e6, sdyFlip_dist]

end RieszChaos.ProofsB
