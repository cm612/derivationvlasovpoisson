module

public import ChaosF.Section6.Proofs.GuardKernel

@[expose] public section

namespace ChaosF.Proofs

open S6

/-- A positional change at the cutoff scale preserves the inverse-square shell price. -/
theorem arr_omit_kernel {Bs : ℕ → ℝ} {R : ℝ} {K : Pos → Pos}
    (hK : IsTrunc Bs R K) (hR : 0 < R) (x v : Pos) (h : ‖x - v‖ ≤ 3 * R)
    (r : ℝ) (hr : 0 < r) (hrx : r ≤ 2 * max R ‖x‖) :
    ‖K v‖ ≤ 64 * max 1 (Bs 0) / r ^ 2 := by
  have hx : ‖x‖ ≤ ‖x - v‖ + ‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - v) v
  have hmax : max R ‖x‖ ≤ 4 * (R + ‖v‖) :=
    max_le (by linarith only [hR, norm_nonneg v])
      (by linarith only [hR, norm_nonneg v, hx, h])
  have hrad : r / 8 ≤ R + ‖v‖ := by linarith only [hrx, hmax]
  have hr₈ : 0 < r / 8 := by positivity
  have hB : 0 ≤ max 1 (Bs 0) := zero_le_one.trans (le_max_left _ _)
  calc
    _ ≤ max 0 (Bs 0) / (R + ‖v‖) ^ 2 := guard_KR_norm hK hR v
    _ ≤ max 1 (Bs 0) / (R + ‖v‖) ^ 2 :=
      div_le_div_of_nonneg_right (max_le_max zero_le_one le_rfl) (sq_nonneg _)
    _ ≤ max 1 (Bs 0) / (r / 8) ^ 2 :=
      div_le_div_of_nonneg_left hB (sq_pos_of_pos hr₈) (pow_le_pow_left₀ hr₈.le hrad 2)
    _ = _ := by ring

end ChaosF.Proofs
