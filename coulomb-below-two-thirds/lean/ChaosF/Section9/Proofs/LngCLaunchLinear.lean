module

public import ChaosF.Section3.Proofs.VisitOne

/-! A reference encounter constrains the launch position relative to the free flights. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set

/-- At a reference encounter, replacing both trajectories by their launch tangents costs at most `8 * Cf * H²`. -/
lemma lngC_launch_linear {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ}
    (ht : t₀ ∈ Icc 0 T) {H : ℝ} (hH : 2 * H < pad) (z y : Phase) {u : ℝ}
    (hu : u ∈ Icc 0 (2 * H)) {r : ℝ} (hr : ‖(ref φ t₀ u z).1 - (ref φ t₀ u y).1‖ ≤ r) :
    ‖y.1 - (z.1 + u • (z.2 - y.2))‖ ≤ r + 8 * Cf * H ^ 2 := by
  have htpad : t₀ ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hwin (s : ℝ) (hs : s ∈ Icc 0 u) : t₀ + s ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hs.1, hf.pad_pos], by linarith [ht.2, hs.2, hu.2]⟩
  let free (w : Phase) := w.1 + u • w.2
  let refPos (w : Phase) := (ref φ t₀ u w).1
  have herr (w : Phase) : ‖refPos w - free w‖ ≤ 4 * Cf * H ^ 2 := by
    have hinit : ref φ t₀ 0 w = w := by rw [ref, add_zero, hφ.self t₀ htpad]
    obtain ⟨_, h⟩ := vp_compare_straight T pad Cf cf f hf φ hφ t₀ htpad w w.1 w.2 0 u 0 0
      le_rfl le_rfl hu.1 hwin (by simp [hinit]) (by simp [hinit])
    have h' : ‖refPos w - free w‖ ≤ Cf * u * u := by
      simpa only [refPos, free, sub_zero, zero_add] using h
    calc
      _ ≤ Cf * u * u := h'
      _ = Cf * u ^ 2 := by ring
      _ ≤ Cf * (2 * H) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 2) hf.C_pos.le
      _ = _ := by ring
  have hleft := norm_sub_le_norm_sub_add_norm_sub (free y) (refPos y) (free z)
  rw [norm_sub_rev (free y) (refPos y)] at hleft
  have hright := norm_sub_le_norm_sub_add_norm_sub (refPos y) (refPos z) (free z)
  rw [norm_sub_rev (refPos y) (refPos z)] at hright
  have heq : y.1 - (z.1 + u • (z.2 - y.2)) = free y - free z := by
    dsimp only [free]
    rw [smul_sub]
    abel
  rw [heq]
  exact hleft.trans (by linarith only [hright, herr y, herr z, (show ‖refPos z - refPos y‖ ≤ r from hr)])

end ChaosF.Proofs
