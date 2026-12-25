module

public import ChaosF.Section7.Proofs.ArrTubeRequest
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section6.Proofs.PairCapScales

/-! # Scale conditions for reference path windows -/

@[expose] public section
namespace ChaosF.Proofs
open S6

private theorem arr_window_tau_small (Cf : ℝ) :
    ∃ n : ℕ, ∀ N ≥ n, scTau N ≤ 1 ∧ (1 + Cf) * scTau N ≤ 1 / 2 := by
  let B : ℝ := max 1 (1 + Cf)
  have hB : 1 ≤ B := le_max_left _ _
  have hCf : 1 + Cf ≤ B := le_max_right _ _
  have hBp : 0 < 2 * B := by linarith
  obtain ⟨n, hn⟩ := cap_small_power (100194 * eta) (1 / (2 * B))
    (by norm_num [eta]) (div_pos one_pos hBp)
  refine ⟨n, fun N hN => ?_⟩
  have hτ : scTau N ≤ 1 / (2 * B) := by
    simpa only [scTau, powScale, Int.cast_neg, Int.cast_ofNat, neg_mul] using hn N hN
  have hτ₀ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hmul := (le_div_iff₀ hBp).mp hτ
  refine ⟨hτ.trans ((div_le_iff₀ hBp).mpr (by linarith)), ?_⟩
  exact (mul_le_mul_of_nonneg_right hCf hτ₀).trans (by linarith only [hmul])

private theorem arr_window_mesh_small :
    ∃ n : ℕ, ∀ N ≥ n, 0 < N → 32 / (N : ℝ) ≤ scRf N := by
  obtain ⟨n, hn⟩ := cap_small_power (1 - 501919 * eta) (1 / 32)
    (by norm_num [eta]) (by norm_num)
  refine ⟨n, fun N hN hpos => ?_⟩
  have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hpos
  have hscale : 32 * (N : ℝ) ^ (-(1 - 501919 * eta)) ≤ 1 := by
    linarith only [hn N hN]
  calc
    32 / (N : ℝ) = (32 * (N : ℝ) ^ (-(1 - 501919 * eta))) * scRf N := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc]
      simp only [scRf, powScale, Int.cast_neg, Int.cast_ofNat, neg_mul]
      rw [← Real.rpow_add hNp]
      congr 2 <;> ring
    _ ≤ scRf N := by
      have hR : 0 ≤ scRf N := Real.rpow_nonneg hNp.le _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale hR

theorem arr_window_setup (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ F : Pred, ∀ s,
      F.Setup s P Bs T pad Cf cf N → arr_WindowSetup F s N pad Cf cf := by
  obtain ⟨nτ, hτ⟩ := arr_window_tau_small Cf
  obtain ⟨nm, hm⟩ := arr_window_mesh_small
  obtain ⟨nv, hv⟩ := pth_log_small 1 1 2 one_pos
  obtain ⟨nt, ht⟩ := exists_nat_ge (max T (1 + Cf * T))
  refine ⟨max 16 (max nτ (max nm (max nv nt))), fun N hN F s h => ?_⟩
  have hpop : 16 ≤ N := by omega
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hTN : max T (1 + Cf * T) ≤ (N : ℝ) :=
    ht.trans (Nat.cast_le.mpr (by omega))
  have hlog : logScale N ^ 2 / (N : ℝ) ≤ 1 / 2 := by
    simpa only [one_mul, Real.rpow_one] using hv N (by omega)
  have hspeed : logScale N ^ 2 ≤ (N : ℝ) := by
    linarith only [(div_le_iff₀ hNp).mp hlog, hNp]
  obtain ⟨hs, hsm⟩ := hτ N (by omega)
  refine ⟨h.env, h.mem, h.ok.start, h.ok.stop, h.ok.length, hs, hsm, hpop,
    ?_, ?_, hspeed, hm N (by omega) (by omega)⟩
  · rw [h.time]
    exact (le_max_right _ _).trans hTN
  · rw [h.time]
    exact (le_max_left _ _).trans hTN

end ChaosF.Proofs
