module

public import ChaosF.Section9.Proofs.LngBLaunchSep

/-! # A lower speed bound at encounters between distinct launch groups -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set

theorem lngA_part_slow {N : ℕ} (hN : 2≤N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (u : ℝ) (hu : u ∈ Icc 0 D.tf) (i j : Fin N)
    (hi : ∀ s ∈ Icc 0 u, ‖(D.γ s i).2-(D.γ 0 i).2‖ ≤ sc xr N)
    (hj : ∀ s ∈ Icc 0 u, ‖(D.γ s j).2-(D.γ 0 j).2‖ ≤ sc xr N)
    (hout : j ∉ grp D i) (hr : D.r u i j ≤ sc xb N) :
    sc xr N ≤ D.w u i j := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ := zero_lt_one.trans_le hN₁
  have hnear : D.r u i j ≤ 20 * sc (xT+xr) N := by
    refine hr.trans ((Real.rpow_le_rpow_of_exponent_le hN₁ (show xb ≤ xT+xr by norm_num [xb, xT, xr, eta])).trans ?_)
    exact le_mul_of_one_le_left (Real.rpow_nonneg hN₀.le _) (by norm_num)
  have hlaunch := lngB_launch_sep hN D hD i j hout hu hnear hi hj
  have hui := hi u ⟨hu.1, le_rfl⟩
  have huj := hj u ⟨hu.1, le_rfl⟩
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (D.γ 0 i).2 (D.γ u i).2 (D.γ 0 j).2
  rw [norm_sub_rev (D.γ 0 i).2 (D.γ u i).2] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (D.γ u i).2 (D.γ u j).2 (D.γ 0 j).2
  change sc xr N ≤ ‖(D.γ u i).2-(D.γ u j).2‖
  have hp : 0 ≤ sc xr N := Real.rpow_nonneg hN₀.le _
  linarith only [hlaunch, hui, huj, h₁, h₂, hp]

end ChaosF.Proofs
