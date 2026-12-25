module

public import RieszChaos.ProofsB.Dense.ShortFrameBackwardCompact
public import RieszChaos.ProofsB.InfoGram.EncounterVolume

/-! # A fixed initial density cap suffices for the full physical crossing set -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric

/-- The whole crossing box, not just its centres, is pulled back
inside a common compact initial label region. Exact transport gives
the same lower density bound at the crossing time. -/
theorem dense_short_encounter_mass_caps {T B V δ ξ r l : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (H : SoftVlasovFrameFields T f Φ)
    (hB : 0 ≤ B) (hV : 0 ≤ V) (hField : ∀ s∈softTimeInterval T,∀ x : Pos,
      ‖rieszField 2 f s x‖ ≤ B)
    {s : ℝ} (hs : s∈softTimeInterval T) (hs1 : s ≤ 1)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hξ : ξ ≤ 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {v w e : Pos} (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ V) (he : ‖e‖=1)
    (hLower : ∀ p∈closedBall (0:Phase) (2*(V+3)+B),l ≤ f 0 p)
    (hTrans : ∀ p,f s (Φ s 0 p)=f 0 p)
    {p q : Phase} (hbox : (Φ s 0 p,Φ s 0 q)∈infoGram_encounterBox
      (closedBall (0:Pos) (δ/2)) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r (δ/2)) :
    l ≤ f s (Φ s 0 p) ∧ l ≤ f s (Φ s 0 q) ∧
      ‖p‖ ≤ 2*(V+3)+B ∧ ‖q‖ ≤ 2*(V+3)+B := by
  let a := Φ s 0 p
  let b := Φ s 0 q
  obtain ⟨ha₁,ha₂,hb₂,hb₁⟩ := hbox
  have hpa : ‖a.1‖ ≤ δ/2 := by simpa [a,mem_closedBall] using ha₁
  have hva : ‖a.2-v‖ ≤ ξ := by simpa only [a,mem_closedBall,dist_eq_norm] using ha₂
  have hvb : ‖b.2-w‖ ≤ ξ := by simpa only [b,mem_closedBall,dist_eq_norm] using hb₂
  have hxb : ‖b.1-(a.1-r • e)‖ ≤ δ/2*r := by
    simpa only [a,b,mem_closedBall,dist_eq_norm] using hb₁
  have ha : ‖a‖ ≤ V+3 := by
    rw [Prod.norm_def]
    apply max_le
    · linarith
    · have H := norm_add_le (a.2-v) v
      rw [sub_add_cancel] at H
      linarith
  have hb : ‖b‖ ≤ V+3 := by
    rw [Prod.norm_def]
    apply max_le
    · have H := norm_add_le (b.1-(a.1-r • e)) (a.1-r • e)
      rw [sub_add_cancel] at H
      have H' := norm_sub_le a.1 (r • e)
      rw [norm_smul,Real.norm_of_nonneg hr,he,mul_one] at H'
      have hDr := mul_le_of_le_one_right (show 0 ≤ δ/2 by positivity) hr₁
      linarith
    · have H := norm_add_le (b.2-w) w
      rw [sub_add_cancel] at H
      linarith
  have h0 : (0:ℝ)∈softTimeInterval T := ⟨le_rfl,hs.1.trans hs.2⟩
  have HP := dense_short_frame_backward_compact H hB (by positivity : 0 ≤ V+3) hField hs hs1 a ha
  have HQ := dense_short_frame_backward_compact H hB (by positivity : 0 ≤ V+3) hField hs hs1 b hb
  change ‖Φ 0 s (Φ s 0 p)‖ ≤ _ at HP
  change ‖Φ 0 s (Φ s 0 q)‖ ≤ _ at HQ
  rw [H.composition 0 h0 s hs 0 h0,H.identity 0 h0] at HP HQ
  refine ⟨?_,?_,HP,HQ⟩
  · rw [hTrans]
    exact hLower p (by simpa [mem_closedBall] using HP)
  · rw [hTrans]
    exact hLower q (by simpa [mem_closedBall] using HQ)

end RieszChaos.ProofsB
