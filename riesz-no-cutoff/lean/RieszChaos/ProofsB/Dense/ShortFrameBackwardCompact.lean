module

public import RieszChaos.ProofsB.Dense.ShortFrameVelocity

/-! # Compact crossing states have uniformly bounded initial labels -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem dense_short_frame_backward_compact {T B R : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hField : ∀ s∈softTimeInterval T,∀ x : Pos,‖rieszField 2 f s x‖ ≤ B)
    {s : ℝ} (hs : s∈softTimeInterval T) (hs1 : s ≤ 1)
    (p : Phase) (hp : ‖p‖ ≤ R) :
    ‖Φ 0 s p‖ ≤ 2*R+B := by
  have h0 : (0:ℝ)∈softTimeInterval T := ⟨le_rfl,hs.1.trans hs.2⟩
  have hV (r : ℝ) (hr : r∈Icc 0 s) : ‖(Φ r s p).2‖ ≤ R+B := by
    have hrT : r∈softTimeInterval T := ⟨hr.1,hr.2.trans hs.2⟩
    have H₁ := dense_short_frame_velocity_move H hField hs hrT p
    rw [abs_of_nonpos (sub_nonpos.mpr hr.2)] at H₁
    have H₂ := norm_add_le ((Φ r s p).2-p.2) p.2
    rw [sub_add_cancel] at H₂
    have hAr : -(r-s) ≤ 1 := by linarith [hr.1]
    have hb := mul_le_of_le_one_right hB hAr
    linarith [norm_snd_le p]
  let X (r : ℝ) := (Φ r s p).1
  have hD (r : ℝ) (hr : r∈Icc 0 s) : HasDerivWithinAt X (Φ r s p).2 (Icc 0 s) r :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r
      ((H.deriv r ⟨hr.1,hr.2.trans hs.2⟩ s hs p).mono (Icc_subset_Icc_right hs.2))
  have H₃ := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hV ⟨hs.1,le_rfl⟩ ⟨le_rfl,hs.1⟩
  change ‖(Φ 0 s p).1-(Φ s s p).1‖ ≤ (R+B)*‖0-s‖ at H₃
  rw [H.identity s hs,zero_sub,norm_neg,Real.norm_eq_abs,abs_of_nonneg hs.1] at H₃
  have H₄ := norm_add_le ((Φ 0 s p).1-p.1) p.1
  rw [sub_add_cancel] at H₄
  rw [Prod.norm_def]
  apply max_le
  · linarith [norm_fst_le p,mul_le_of_le_one_right (add_nonneg hR hB) hs1]
  · linarith [hV 0 ⟨le_rfl,hs.1⟩]

end RieszChaos.ProofsB
