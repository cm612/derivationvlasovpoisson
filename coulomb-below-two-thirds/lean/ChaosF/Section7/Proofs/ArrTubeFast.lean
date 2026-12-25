module

public import ChaosF.Section7.Proofs.OutFarSpeed
public import ChaosF.Section6.Proofs.CoarseHitOccupation

/-! Affine approximation for a short segment of a fast reference path. -/

@[expose] public section

namespace ChaosF.Proofs

open Set

private lemma arr_tube_padded {T pad u : ℝ} (hp : 0 < pad) (hu : u ∈ Icc 0 T) :
    u ∈ paddedWindow T pad :=
  ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem arr_tube_vel {E : Env} {pad Cf cf s : ℝ} (hE : E.Good pad Cf cf)
    (hs : s ∈ Icc 0 E.T) (w : Phase) (t : ℝ) (ht : t ∈ Icc 0 E.T) :
    ‖(E.φ t s w).2 - w.2‖ ≤ Cf * E.T := by
  have hwin' : Icc (0 : ℝ) (0 + E.T) ⊆ paddedWindow E.T pad :=
    fun _ hu => arr_tube_padded hE.data.pad_pos (by simpa only [zero_add] using hu)
  exact coarse_abs_velocity_drift hE.data hE.flow (by simpa only [zero_add] using hs) hwin'
    w t (by simpa only [zero_add] using ht)

theorem arr_tube_fast {E : Env} {pad Cf cf s : ℝ} (hE : E.Good pad Cf cf)
    (hs : s ∈ Icc 0 E.T) {N : ℕ} (hN : 16 ≤ N) (hC : 1 + Cf * E.T ≤ (N : ℝ))
    {l r τ : ℝ} (hl : l ∈ Icc 0 E.T) (hr : r ∈ Icc 0 E.T) (hlr : l ≤ r) (hτ : τ ≤ 1)
    (w z : Phase) (hlen : (r - l) * (1 + ‖w.2‖) ≤ τ) (hfast : (N : ℝ)^2 < ‖w.2‖)
    (hz : ‖z.2‖ ≤ N) (p : ℝ) (hp : p ∈ Icc 0 1) :
    let t := l + p * (r-l)
    ‖((E.φ t s w).1 - (E.φ t s z).1) -
      (((E.φ l s w).1 + p • ((r-l) • w.2)) - (E.φ l s z).1)‖ ≤ 4 / (N : ℝ) := by
  intro t
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl₀ : 0 ≤ r - l := sub_nonneg.mpr hlr
  have hlag₀ : 0 ≤ p * (r-l) := mul_nonneg hp.1 hl₀
  have hlag₁ : p * (r-l) ≤ r-l := mul_le_of_le_one_left hl₀ hp.2
  have ht : t ∈ Icc 0 E.T := by
    constructor <;> dsimp [t] <;> linarith [hl.1, hr.2]
  have hlt : l ≤ t := by dsimp [t]; linarith
  have habs : |t - l| ≤ r - l := by rw [abs_of_nonneg (sub_nonneg.mpr hlt)]; dsimp [t]; linarith
  have hlenN : (r-l) * (N : ℝ)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [hfast]) hl₀).trans (hlen.trans hτ)
  have hlagN : (N : ℝ) * |t-l| ≤ 1 / N := by
    apply (le_div_iff₀ hn).mpr
    have h := mul_le_mul_of_nonneg_right habs (sq_nonneg (N : ℝ))
    nlinarith only [h, hlenN]
  let W (u : ℝ) := (E.φ u s w).1 - (u-l) • w.2
  have hW (u : ℝ) (hu : u ∈ Icc 0 E.T) :
      HasDerivWithinAt W ((E.φ u s w).2 - w.2) (Icc 0 E.T) u := by
    apply HasDerivAt.hasDerivWithinAt
    have hd := hE.flow.deriv s (arr_tube_padded hE.data.pad_pos hs) u (arr_tube_padded hE.data.pad_pos hu) w
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u hd).sub
      (by simpa using ((hasDerivAt_id u).sub_const l).smul_const w.2)
  have hWbound : ‖W t - W l‖ ≤ Cf * E.T * |t-l| := by
    rw [← Real.norm_eq_abs]
    exact (convex_Icc 0 E.T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hW (fun u hu => arr_tube_vel hE hs w u hu) hl ht
  have hW' : ‖W t - W l‖ ≤ 1 / (N : ℝ) := hWbound.trans
    ((mul_le_mul_of_nonneg_right (by linarith [hC]) (abs_nonneg _)).trans hlagN)
  have hz' : ‖(E.φ t s z).1 - (E.φ l s z).1‖ ≤ 2 / (N : ℝ) := by
    calc
      _ ≤ (‖z.2‖ + Cf * E.T) * |t-l| := out_ref_position_modulus hE hs z ht hl
      _ ≤ (2 * (N : ℝ)) * |t-l| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ 2 * (1 / (N : ℝ)) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlagN (by norm_num)
      _ = _ := by ring
  have he : ((E.φ t s w).1 - (E.φ t s z).1) -
      (((E.φ l s w).1 + p • ((r-l) • w.2)) - (E.φ l s z).1) =
      (W t - W l) - ((E.φ t s z).1 - (E.φ l s z).1) := by
    dsimp only [W]
    rw [sub_self, zero_smul, sub_zero, smul_smul,
      show t-l = p*(r-l) by dsimp [t]; ring]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add hW' hz').trans (by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hn.le))

end ChaosF.Proofs
