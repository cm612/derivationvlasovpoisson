module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section9.Proofs.OmiCrossCost

/-! # Bounds for the aligned long intervals and their truncations -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set

lemma lngA_ready_len {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N) :
    0 < blockLen T N ∧ blockLen T N ≤ scBigH N ∧
      sc xT N ≤ longLen T N ∧ longLen T N ≤ 2 * sc xT N := by
  have hH : 0 < scBigH N := powScale_pos _ (by omega)
  have hden : 0 < ⌈T / scBigH N⌉₊ := Nat.one_le_ceil_iff.mpr (div_pos hT hH)
  have hL : 0 < blockLen T N := div_pos hT (by exact_mod_cast hden)
  have hLH : blockLen T N ≤ scBigH N := by
    simpa [endOf, startOf] using omi_block_tf hT hN (blockLen T N) 0
  have hscale : powScale (-160558) N = sc xT N := by norm_num [powScale, sc, xT]
  have hHt : scBigH N ≤ sc xT N := by
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast (show 1 ≤ N by omega)
    · norm_num [scBigH, xT, eta]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hxT : 0 < sc xT N := Real.rpow_pos_of_pos hn _
  refine ⟨hL, hLH, ?_, ?_⟩
  · unfold longLen longN
    rw [hscale]
    exact (div_le_iff₀ hL).mp (Nat.le_ceil _)
  · unfold longLen longN
    rw [hscale]
    have hc := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hxT.le hL.le)) hL
    rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at hc
    linarith [hLH.trans hHt]

lemma lngA_ready_times {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 2 ≤ N)
    {te : ℝ} (hte : te ∈ Icc 0 T) {g : ℕ} (hg : g < nSteps (longLen T N) te) :
    startOf (longLen T N) g ∈ Icc 0 T ∧
      startOf (longLen T N) g ≤ endOf (longLen T N) te g ∧
      endOf (longLen T N) te g ≤ te ∧
      endOf (longLen T N) te g - startOf (longLen T N) g ≤ 2 * sc xT N := by
  obtain ⟨_, _, hlen, hlen'⟩ := lngA_ready_len hT hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < longLen T N := (Real.rpow_pos_of_pos hn _ : 0 < sc xT N).trans_le hlen
  have hstart : startOf (longLen T N) g < te :=
    (lt_div_iff₀ hL).mp (Nat.lt_ceil.mp hg)
  have hnext : startOf (longLen T N) g ≤ ((g : ℝ) + 1) * longLen T N :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  refine ⟨⟨mul_nonneg (Nat.cast_nonneg g) hL.le, hstart.le.trans hte.2⟩,
    le_min hnext hstart.le, min_le_right _ _, ?_⟩
  calc
    _ ≤ ((g : ℝ) + 1) * longLen T N - startOf (longLen T N) g :=
      sub_le_sub_right (min_le_left _ _) _
    _ = longLen T N := by unfold startOf; ring
    _ ≤ _ := hlen'

end ChaosF.Proofs
