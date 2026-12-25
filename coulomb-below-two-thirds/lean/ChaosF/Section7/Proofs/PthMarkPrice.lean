module

public import ChaosF.Section7.RestartDefs

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

/-- Beyond the near radius, excluding slow labels bounds the price of each marked partner. -/
theorem pth_mark_price {N : ℕ} (F : Pred) (L : Restart N) (X : Config N) (b : Bool)
    (S₀ : Finset (Fin N)) (i j : Fin N) (hj : j ∈ S₀.erase i)
    (hd : 0 < L.I.d) (_hD : L.I.d ≤ scD N) (hh : 0 < L.I.h) (hN : 2 ≤ N)
    (hs : ¬ SlowAt F L b X S₀ i) (hr : L.I.pr F.E b (X i) (X j) ≤ 2 * scD N)
    (hfar : ¬ L.I.near F.E b (X i) (X j)) (hdD : L.I.d ≤ dPlus L.I.h N) :
    L.I.pb F.E b (X i) (X j) ≤ charge N / (L.I.d * scum N) := by
  let r := L.I.pr F.E b (X i) (X j)
  let u := L.I.pu F.E b (X i) (X j)
  have hdr : L.I.d ≤ r := hdD.trans (lt_of_not_ge hfar).le
  have hr₀ : 0 < r := hd.trans_le hdr
  have hu₀ : 0 < u := (div_pos hr₀ hh).trans_le (le_max_right _ _)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hum : 0 < scum N := mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hn _)
  have hu : 2 * scum N * L.I.d / r < u := by
    apply lt_of_not_ge
    intro hu
    exact hs ⟨j, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj, r, ⟨hdr, hr⟩, le_rfl,
      (max_comm (r / L.I.h) ‖(X i).2 - (X j).2‖).trans_le hu⟩
  have hprod : L.I.d * scum N ≤ r * u := by
    have h := (div_lt_iff₀ hr₀).mp hu
    linarith [mul_nonneg hd.le hum.le]
  have hq : 0 ≤ charge N := by rw [charge]; positivity
  change charge N / (r * u) ≤ charge N / (L.I.d * scum N)
  exact (div_le_div_iff₀ (mul_pos hr₀ hu₀) (mul_pos hd hum)).mpr
    (mul_le_mul_of_nonneg_left hprod hq)

end ChaosF.Proofs
