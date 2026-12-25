module

public import ChaosF.Section9.Proofs.LngCTargetPartition
public import ChaosF.Section9.Proofs.LngCTargetTrack

/-! # Position tracking on a target partition window -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngC_target_window {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} {P : Pm} (hr : Ready P D T pad Cf cf f) (hpad : D.tf < pad)
    {H : Entries N} {i : Fin N} {C : ℝ} (hC : 0 < C)
    (hreg : ∀ u ∈ Icc 0 D.tf, u ≤ entry D H i →
      ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ 2 * sc xD N ∧
      ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) i →
        ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ C * sc (xT + x) N)
    (hreg' : ∀ u ∈ Icc 0 D.tf, u ≤ entry D H i →
      ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ 3 * sc xT N * (2 * sc xD N))
    {t x y u : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H i) (hx : IsLvl N x)
    (hy : y = x ∨ IsPrev N x y) (hu : u ∈ Icc 0 (lngC_target_time D H i t y)) :
    ‖(D.γ u i).1 - (D.bar u i).1‖ ≤ (2 * C + 12) * sc (xT + x) N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs (z : ℝ) : 0 ≤ sc z N := Real.rpow_nonneg hn.le _
  have hadd (z : ℝ) : sc (xT + z) N = sc xT N * sc z N := Real.rpow_add hn _ _
  have hut : u ≤ t := hu.2.trans (lngC_target_time_mem H i ht y).2
  have huD : u ∈ Icc 0 D.tf := ⟨hu.1, hut.trans ht.2⟩
  have huE := hut.trans he
  have hyl : IsLvl N y := hy.elim (fun h => h.symm ▸ hx) And.left
  have hxy : sc y N ≤ 2 * sc x N := by
    rcases hy with rfl | hp
    · linarith [hs y]
    · exact lngC_target_gap hN hx hp
  have hscale : sc (xT + y) N ≤ 2 * sc (xT + x) N := by
    rw [hadd y, hadd x]
    exact (mul_le_mul_of_nonneg_left hxy (hs _)).trans_eq (by ring)
  by_cases hyd : y = xD
  · have hp := hreg' u huD huE
    have hs' : sc (xT + xD) N ≤ 2 * sc (xT + x) N := hyd ▸ hscale
    calc
      _ ≤ 6 * sc (xT + xD) N := hp.trans_eq (by rw [hadd]; ring)
      _ ≤ 6 * (2 * sc (xT + x) N) := mul_le_mul_of_nonneg_left hs' (by norm_num)
      _ ≤ _ := by nlinarith only [mul_nonneg hC.le (hs (xT + x))]
  · have htime : u ≤ att D H (sc y N) i + sc (xT + y - xD) N := by
      have hu' := hu.2
      rw [lngC_target_time, ite_eq_right hyd] at hu'
      exact hu'.trans (min_le_right _ _)
    calc
      _ ≤ (C + 2) * sc (xT + y) N := lngC_target_track hN hr hpad hC hreg hyl.1 huD huE htime
      _ ≤ (C + 2) * (2 * sc (xT + x) N) := mul_le_mul_of_nonneg_left hscale (by linarith)
      _ ≤ _ := by nlinarith only [hs (xT + x)]

end ChaosF.Proofs
