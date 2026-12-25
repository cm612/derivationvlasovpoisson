module

public import ChaosF.Section9.Proofs.LngCPartBase

/-! # Window and off-list counts for the partner selection -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set

private lemma lngA_part_window_row {a b M v ρ x : ℝ}
    (hr : lngC_PartRow a b M v ρ) (hx : x ∈ Icc 0 v) :
    lngC_part_δ ≤ a ∧ x ≤ a ∧ x ≤ b ∧ x ∈ Icc 0 1 ∧ a ≤ 1 := by
  have ha := hr.range.1
  have ha' := hr.range.2.1
  have hb := hr.range.2.2.1
  have hv := hx.2.trans hr.speed.2.1
  norm_num [xf, xD, xr, lngC_part_δ, eta] at ha ha' hb hv ⊢
  exact ⟨by linarith, by linarith, by linarith, ⟨hx.1, by linarith⟩, by linarith⟩

theorem lngA_part_window {N : ℕ} {P : Pm} {D : Block N} (H : lngC_PartBase P D)
    {a b M v ρ x ξ z : ℝ} (hr : lngC_PartRow a b M v ρ) (hx : x ∈ Icc 0 v)
    (hs : lngC_PartSlab a b M x ρ ξ z) (i : Fin N) (s : ℝ) (hs0 : 0 ≤ s) :
    ((lngC_part_hits D a b x i s (2*sc (xT-z) N)).card : ℝ) ≤ sc (M-x-500*lngC_part_δ) N := by
  classical
  obtain ⟨ha, hxa, hxb, hx₁, ha₁⟩ := lngA_part_window_row hr hx
  obtain ⟨hξ, _, _, hmesh, hcore, hz, hbudget, hsep, _⟩ := hs
  have hη : 0 < eta := by norm_num [eta]
  have hz0 : 0 ≤ z := by linarith only [hz, le_max_right (b-a) 0, hη]
  have hz1 : z ≤ 1 := by linarith only [hsep.trans (min_le_left _ _), hx.1, hη, ha₁]
  have hTube : TubeCounts P D.φ (D.t₀+0) (D.γ 0) D.O (fun _ => True) (sc 0 N) := by
    simpa only [add_zero, sc, Real.rpow_zero] using H.launch.tubes
  refine lngC_part_count H.n H.eight H.m H.lc H.small H.flow H.range.2 0 le_rfl D.O
    (fun _ => True) 0 hTube a b x z 0 b ha ⟨hz0, hz1⟩ hxa hxb hx₁ ?_ ?_ (by linarith)
    ?_ z M le_rfl ?_ ?_ s hs0 i (lngC_part_hits D a b x i s (2*sc (xT-z) N)) ?_ ?_
  · linarith only [hsep.trans (min_le_right _ _), hη]
  · linarith only [hz, le_max_left (b-a) 0, hη]
  · linarith only [hcore, hξ, hη]
  · linarith only [hmesh, hξ, hη, le_max_right (b-a) 0]
  · linarith only [hbudget]
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    simpa only [S3.live, Finset.mem_filter, Finset.mem_univ, and_true, true_and] using hj'.1
  · intro j hj
    obtain ⟨u, hu, htouch⟩ := (Finset.mem_filter.mp hj).2.2
    refine ⟨u, hu, ?_, htouch⟩
    simpa only [sub_zero] using htouch.1.2.trans H.range.2

theorem lngA_part_off {N : ℕ} {P : Pm} {D : Block N} (H : lngC_PartBase P D)
    {a b M v ρ x ξ z : ℝ} (hr : lngC_PartRow a b M v ρ) (hx : x ∈ Icc 0 v)
    (hs : lngC_PartSlab a b M x ρ ξ z) (t : ℝ) (ht : 0 ≤ t) (Er : Finset (Fin N))
    (hc : TubeCounts P D.φ (D.t₀+t) (D.γ t) Er (fun _ => True) 1) (i : Fin N) :
    (((lngC_part_hits D a b x i t (sc (xT-ξ) N) \ Er).card) : ℝ) ≤ sc (M-ξ-x-500*lngC_part_δ) N := by
  classical
  obtain ⟨ha, hxa, hxb, hx₁, ha₁⟩ := lngA_part_window_row hr hx
  obtain ⟨hξ, _, hbudget, hmesh, hcore, _⟩ := hs
  have hη : 0 < eta := by norm_num [eta]
  let r := ξ + max (b-a) 0
  have hr' : r ∈ Icc 0 1 := ⟨by unfold r; linarith only [hξ, hη, le_max_right (b-a) 0],
    by unfold r; linarith only [hmesh, hr.power.2, ha₁, hx.1, hη]⟩
  have hTube : TubeCounts P D.φ (D.t₀+t) (D.γ t) Er (fun _ => True) (sc 0 N) := by
    simpa only [sc, Real.rpow_zero] using hc
  refine lngC_part_count H.n H.eight H.m H.lc H.small H.flow H.range.2 t ht Er
    (fun _ => True) 0 hTube a b x r ξ (b+ξ) ha hr' hxa hxb hx₁ ?_ ?_ le_rfl ?_
    ξ (M-ξ) ?_ ?_ ?_ t le_rfl i _ ?_ ?_
  · unfold r
    rcases le_total (b-a) 0 with h | h
    · rw [max_eq_right h]
      linarith only [hxb]
    · rw [max_eq_left h]
      linarith only [hxa]
  · unfold r
    linarith only [le_max_left (b-a) 0]
  · linarith only [hcore, hη]
  · unfold r
    linarith only [le_max_right (b-a) 0]
  · unfold r
    linarith only [hmesh]
  · linarith only [hbudget, hη]
  · intro j hj
    simpa only [S3.live, Finset.mem_filter, Finset.mem_univ, and_true, true_and] using (Finset.mem_sdiff.mp hj).2
  · intro j hj
    obtain ⟨u, hu, htouch⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.2
    have hp := dps_sc_pos H.n (xT-ξ)
    have hu' : u ≤ t + sc (xT-ξ) N := hu.2
    exact ⟨u, ⟨hu.1, by linarith only [hu', hp]⟩, by linarith only [hu', hp], htouch⟩

end ChaosF.Proofs
