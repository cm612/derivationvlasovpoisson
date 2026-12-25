module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.CoarseHitOccupation

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

/-- A launch speed bound controls the reference motion over the predictor interval. -/
theorem pth_excess_motion {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (b : Bool)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (_ho : L.Ok F Λ)
    (i : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
    ‖(Z (L.I.from' b) i).2‖ ≤ logScale N ^ 2 →
    ∀ u ∈ Icc F.α F.θ,
      ‖(F.path (L.I.from' b) (Z (L.I.from' b)) i t).1 -
        (F.path (L.I.from' b) (Z (L.I.from' b)) i u).1‖ ≤ (logScale N ^ 2 + Cf) * |t - u| := by
  intro hi u hu
  let s := L.I.from' b
  let z := Z s i
  let φ := fun w => F.E.φ w s z
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    intro w hw
    exact ⟨by linarith [hw.1, h.ok.start, h.env.data.pad_pos],
      by linarith [hw.2, h.ok.stop, h.env.data.pad_pos]⟩
  have he : F.α + (F.θ - F.α) = F.θ := by ring
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hτ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hCf : 0 ≤ Cf := h.env.data.C_pos.le
  have hv (w : ℝ) (hw : w ∈ Icc F.α F.θ) : ‖(φ w).2‖ ≤ logScale N ^ 2 + Cf := by
    have hd := coarse_abs_velocity_drift h.env.data h.env.flow
      (s := s) (α := F.α) (τ := F.θ - F.α) (by simpa only [he] using h.mem)
      (by simpa only [he] using hwin) z w (by simpa only [he] using hw)
    have hd' : ‖(φ w).2 - z.2‖ ≤ Cf := hd.trans (mul_le_of_le_one_right hCf (h.ok.length.trans hτ))
    have htri := norm_add_le ((φ w).2 - z.2) z.2
    rw [sub_add_cancel] at htri
    linarith only [htri, hd', hi]
  have hx (w : ℝ) (hw : w ∈ Icc F.α F.θ) :
      HasDerivWithinAt (fun w => (φ w).1) (φ w).2 (Icc F.α F.θ) w :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w
      (h.env.flow.deriv s (hwin h.mem) w (hwin hw) z)).hasDerivWithinAt
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hx hv (convex_Icc _ _) hu ht
  rw [Real.norm_eq_abs] at hm
  exact hm

/-- A pair visiting the cutoff region stays within the range of the dyadic dwell estimate. -/
theorem pth_excess_range {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (b : Bool)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ)
    (hs : 5 + 2 * (logScale N ^ 2 + Cf) ≤ (N : ℝ)) (i k : Fin N) (t : ℝ)
    (ht : t ∈ Icc F.α F.θ) :
    let X := Z (L.I.from' b)
    let x u := (F.rel (L.I.from' b) X i k u).1
    ‖(X i).2‖ ≤ logScale N ^ 2 → ‖(X k).2‖ ≤ logScale N ^ 2 →
    ‖x t‖ ≤ 5 * scRf N → ∀ u ∈ Icc F.α F.θ, max (scRf N) ‖x u‖ ≤ (N : ℝ) := by
  intro X x hi hk hxt u hu
  let M := logScale N ^ 2 + Cf
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) h.env.data.C_pos.le
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hR : scRf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hτ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
  have hΔ : |t - u| ≤ 1 :=
    (abs_le.mpr ⟨by linarith [ht.1, hu.2, h.ok.length],
      by linarith [ht.2, hu.1, h.ok.length]⟩).trans hτ
  have hMove : ‖x t - x u‖ ≤ 2 * M := by
    unfold x Pred.rel
    rw [Prod.fst_sub, Prod.fst_sub, sub_sub_sub_comm]
    calc
      _ ≤ M * |t - u| + M * |t - u| :=
        (norm_sub_le _ _).trans (add_le_add
          (pth_excess_motion F L Z P Bs T pad Cf cf Λ hN b h ho i t ht hi u hu)
          (pth_excess_motion F L Z P Bs T pad Cf cf Λ hN b h ho k t ht hk u hu))
      _ ≤ _ := by linarith only [mul_le_of_le_one_right hM hΔ]
  apply max_le (hR.trans hn)
  calc
    _ ≤ ‖x t - x u‖ + ‖x t‖ := by
      rw [norm_sub_rev (x t) (x u)]
      simpa only [sub_add_cancel] using norm_add_le (x u - x t) (x t)
    _ ≤ _ := by linarith only [hMove, hxt, hR, hs]

end ChaosF.Proofs
