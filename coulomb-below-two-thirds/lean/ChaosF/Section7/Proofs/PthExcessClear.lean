module

public import ChaosF.Section7.Proofs.PthExcessOuterOne
public import ChaosF.Section7.Proofs.PthShortGeometry

/-! # Marker encounters far from the omitted-trajectory cover -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_excess_is_clear {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (χ : ℝ → ℝ) {pad Cf cf κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    {U : Fin N → ℝ → Pos} {C : Finset Pos}
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (hh₁ : L.I.h ≤ 1) (hr : scRf N ≤ L.I.h)
    (hδ : (N : ℝ) ^ (-c₀) * L.I.d ≤ L.I.h)
    (hlog : 2 + logScale N ^ 2 + Cf ≤ logScale N ^ 3 / 8) (hM : 8 ≤ logScale N ^ 3)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hcov : ∀ k ∈ Sᶜ, ∀ u ∈ Icc L.I.a L.I.b,
      (∃ v ∈ C, ‖(Z u k).1 - v‖ ≤ L.I.h) ∧
      ∀ a, ∃ v ∈ C, ‖(L.I.ref F.E Z a u k).1 - v‖ ≤ L.I.h)
    (P : Prof) (Bs : ℕ → ℝ) (T : ℝ) (b : Bool)
    (hf : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hh' : L.I.h ≤ L.h')
    (i k : Fin N) (hi : i ∈ S) (hk : k ∈ S) (hm : Marked' F L b (Z (L.I.from' b)) i k)
    (hfar : ∀ v ∈ C, ¬ ‖(Z (L.I.from' b) i).1 - v‖ ≤ 16 * logScale N ^ 3 * L.h') :
    pth_excess_clear F L Z S₀ i ∧ pth_excess_clear F L Z S₀ k := by
  let s := L.I.from' b
  let X := fun j => (Z s j).1
  let B := logScale N ^ 3
  let V := logScale N ^ 2 + Cf
  have hB : 0 ≤ B := by dsimp only [B]; linarith
  have hV : 0 ≤ V := add_nonneg (sq_nonneg _) hE.data.C_pos.le
  have hh₀ := hh.le.trans hh'
  obtain ⟨t, ht', hta, htb, hclose⟩ := hm
  have hs := miss_from_mem ht b
  have htime : |t - s| ≤ 4 * L.h' := by
    apply abs_le.mpr
    exact ⟨by linarith [ht.length, hs.2], by linarith [ht.length, hs.1]⟩
  have hwin : s ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [ht.start, hs.1, hE.data.pad_pos],
      by linarith [ht.stop, hs.2, hE.data.pad_pos]⟩
  have hmove (j : Fin N) (hj : j ∈ S) :
      ‖(F.path s (Z s) j t).1 - X j‖ ≤ V * (4 * L.h') := by
    have hb := pth_excess_motion F L Z P Bs T pad Cf cf Λ₀ hN b hf h.ok j t ht'
      ((h.tests b).visits.speed j hj) s hf.mem
    change ‖(F.path s (Z s) j t).1 - (F.E.φ s s (Z s j)).1‖ ≤ V * |t - s| at hb
    rw [hE.flow.self s hwin] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left htime hV)
  have hnear : ‖X i - X k‖ ≤ 2 * B * L.h' := by
    have hsplit := norm_sub_le_norm_sub_add_norm_sub (X i) (F.path s (Z s) i t).1 (X k)
    have hsplit' := norm_sub_le_norm_sub_add_norm_sub (F.path s (Z s) i t).1
      (F.path s (Z s) k t).1 (X k)
    rw [norm_sub_rev (X i) (F.path s (Z s) i t).1] at hsplit
    have hsep : ‖(F.path s (Z s) i t).1 - (F.path s (Z s) k t).1‖ ≤ 5 * scRf N := hclose
    have h₁ : 5 * scRf N ≤ B * L.h' :=
      mul_le_mul (show 5 ≤ B by dsimp only [B]; linarith) (hr.trans hh')
        (by unfold scRf powScale; positivity) hB
    have h₂ : 8 * V * L.h' ≤ B * L.h' := by
      apply mul_le_mul_of_nonneg_right _ hh₀
      dsimp only [V, B]
      linarith
    nlinarith only [hsplit, hsplit', hsep, hmove i hi, hmove k hk, h₁, h₂]
  have hclear (j : Fin N) (hj : j ∈ S) (hn : ‖X i - X j‖ ≤ 2 * B * L.h') :
      pth_excess_clear F L Z S₀ j := by
    intro l hl u hu
    have hl' : l ∈ Sᶜ := Finset.mem_compl.mpr (fun hs => hl ((h.tests b).sub hs))
    have hsource := hcov l hl' u hu
    have htarg := pth_short_move F L Z hE ht hh hh₁ h hδ hlog b j hj u hu
    have hfar' (v : Pos) (hv : v ∈ C) : B * L.I.h / 2 < ‖X j - v‖ := by
      have hf' : 16 * B * L.h' < ‖X i - v‖ := lt_of_not_ge (hfar v hv)
      have htri := norm_sub_le_norm_sub_add_norm_sub (X i) (X j) v
      have hhB := mul_le_mul_of_nonneg_left hh' hB
      have hBB := mul_nonneg hB hh₀
      linarith only [hf', htri, hn, hhB, hBB]
    obtain ⟨v, hv, hv'⟩ := hsource.1
    refine ⟨(pth_short_gap _ _ _ v hh hM htarg.1 hv' (hfar' v hv)).1, ?_⟩
    intro a
    obtain ⟨w, hw, hw'⟩ := hsource.2 a
    exact (pth_short_gap _ _ _ w hh hM (htarg.2 a) hw' (hfar' w hw)).1
  exact ⟨hclear i hi (by rw [sub_self, norm_zero]; positivity), hclear k hk hnear⟩

end ChaosF.Proofs
