module

public import ChaosF.Section9.Proofs.LngBMembers
public import ChaosF.Section9.Proofs.LngBMotion
public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: velocity bounds on the exterior of a long prefix (L10083–10132) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9
open Set Classical

theorem lngB_occ_vel (P : Pm) (Cf : ℝ) (hc : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ {T pad cf : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N), Ready P D T pad Cf cf f → D.tf < pad → ∀ H, IsHistory D H →
      ∀ n t, Current D H n t → ∀ j ∉ before D H n, ∀ u ∈ Icc 0 t,
        u ≤ entry D H j ∧ (‖(D.γ u j).2 - (D.bar u j).2‖ ≤ guard D j →
          ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ sc xr N ∧ ‖(D.γ u j).2‖ ≤ 2 * logScale N ^ 2) := by
  obtain ⟨N₀, hN₀⟩ := lp_absorb (2 + 2 * Cf) (xr - xf) (by norm_num [xr, xf, eta])
  refine ⟨N₀, ?_⟩
  intro N hlarge hN T pad cf f D hR hpad H hH n t ht j hj u hu
  have huD : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans ht.2.2.1⟩
  have hjO : j ∉ D.O := fun h => hj (Finset.mem_union_left _ h)
  have hjt : t ≤ entry D H j := by
    unfold S9.entry
    rw [ite_eq_right hjO]
    apply le_csInf (Set.nonempty_of_mem (Set.mem_union_left _ (Set.mem_singleton _)))
    rintro v (hv | ⟨k, hk, hjgrp, rfl⟩)
    · rw [Set.mem_singleton_iff] at hv
      linarith [ht.2.2.1]
    · have hnk : n ≤ k := by
        by_contra! hkn
        apply hj
        unfold S9.before
        rw [min_eq_left ht.1]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hkn, hjgrp⟩)
      exact (ht.2.2.2.2 (hnk.trans_lt hk)).trans (hH.mono n k hnk hk)
  refine ⟨hu.2.trans hjt, ?_⟩
  intro htrack
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hf₀ : 0 ≤ sc xf N := Real.rpow_nonneg hn.le _
  have hguard : guard D j ≤ 2 * sc xf N := by
    unfold S9.guard
    split
    · linarith
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xD, xf, eta])) (by norm_num)
  have htime : u ≤ 2 * sc xf N := huD.2.trans (hR.physical.range.2.trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, xf, eta])) (by norm_num)))
  have hbar : ‖(D.bar u j).2 - (D.γ 0 j).2‖ ≤ Cf * u := by
    simpa only [lngB_bar_zero D hR.physical hpad j] using
      lngB_bar_vel_change D hR.physical hpad hR.data j huD
  have hvel : ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ sc xr N := by
    calc
      _ ≤ ‖(D.γ u j).2 - (D.bar u j).2‖ + ‖(D.bar u j).2 - (D.γ 0 j).2‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * sc xf N + Cf * (2 * sc xf N) :=
        add_le_add (htrack.trans hguard) (hbar.trans (mul_le_mul_of_nonneg_left htime hc.le))
      _ = (2 + 2 * Cf) * sc xf N := by ring
      _ ≤ sc (xr - xf) N * sc xf N := mul_le_mul_of_nonneg_right (hN₀ N hlarge) hf₀
      _ = sc xr N := by unfold sc; rw [← Real.rpow_add hn, sub_add_cancel]
  refine ⟨hvel, ?_⟩
  have hsc : sc xr N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [xr, eta])
  have hlog : 1 ≤ logScale N ^ 2 := one_le_pow₀ (st_logScale_one hN)
  have hinit := (hR.launch.speed j hjO).1
  calc
    ‖(D.γ u j).2‖ ≤ ‖(D.γ 0 j).2‖ + ‖(D.γ u j).2 - (D.γ 0 j).2‖ := by
      conv_lhs => rw [show (D.γ u j).2 = (D.γ 0 j).2 + ((D.γ u j).2 - (D.γ 0 j).2) by abel]
      exact norm_add_le _ _
    _ ≤ logScale N ^ 2 + 1 := add_le_add hinit (hvel.trans hsc)
    _ ≤ _ := by linarith

#print axioms lngB_occ_vel

end ChaosF.Proofs
