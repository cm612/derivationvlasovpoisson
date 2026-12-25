module

public import ChaosF.Section7.Proofs.HatErrD5

/-! # hat_error glue (G3): the scale comparison `K scRf ≤ r` for large `N` -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6

/-- For each constant `K`, `K scRf(N) ≤ r(N) = d_+/λ` for all large `N`. -/
theorem hte_scale_eventually (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * scRf N ≤ dPlus (sch1 N) N / scLam N := by
  obtain ⟨N₀, h⟩ := hte_eventually_pow (1 / 400) (by norm_num) K
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNK : K ≤ (N : ℝ) ^ (1 / 400 : ℝ) := h N (le_trans (le_max_left _ _) hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpos : (0 : ℝ) < (N : ℝ) ^ (((-501919 : ℤ) : ℝ) * eta) := Real.rpow_pos_of_pos hN0 _
  have hmono : (N : ℝ) ^ (1 / 400 : ℝ) ≤ (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta -
      ((-501919 : ℤ) : ℝ) * eta) :=
    Real.rpow_le_rpow_of_exponent_le hN1r (by unfold eta; norm_num)
  have hsplit : (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta) =
      (N : ℝ) ^ (((-501919 : ℤ) : ℝ) * eta) * (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta -
        ((-501919 : ℤ) : ℝ) * eta) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  rw [hte_rr_pow (by omega)]
  unfold scRf powScale
  calc K * (N : ℝ) ^ (((-501919 : ℤ) : ℝ) * eta)
      ≤ (N : ℝ) ^ (1 / 400 : ℝ) * (N : ℝ) ^ (((-501919 : ℤ) : ℝ) * eta) :=
        mul_le_mul_of_nonneg_right hNK hpos.le
    _ ≤ (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta -
          ((-501919 : ℤ) : ℝ) * eta) * (N : ℝ) ^ (((-501919 : ℤ) : ℝ) * eta) :=
        mul_le_mul_of_nonneg_right hmono hpos.le
    _ = (N : ℝ) ^ ((-1 - (-219583 : ℝ) * eta) / 2 - 108759 * eta) := by
        rw [hsplit]
        ring

end S7

end ChaosF
