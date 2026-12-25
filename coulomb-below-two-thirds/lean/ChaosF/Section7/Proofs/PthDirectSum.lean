module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthScales

@[expose] public section

namespace ChaosF.Proofs
open ChaosF.S7

/-- Sum the direct pair estimates on the kept set and enlarge to the tested set. -/
theorem pth_direct_sum {N : ℕ} (S : Finset (Fin N)) (P Q : Fin N → Fin N → Prop)
    [DecidableRel P] [DecidableRel Q] (W X D : Fin N → Fin N → ℝ)
    (hsub : ∀ i ∈ S, ∀ j ∈ S.erase i, P i j → Q i j)
    (hw : ∀ i j, 0 ≤ W i j) (hd : ∀ i j, 0 ≤ D i j)
    (hx : ∀ i ∈ S, ∀ j ∈ S.erase i, P i j → W i j ≠ 0 → X i j ≤ 576 * D i j) :
    (∑ i ∈ S, ∑ j ∈ (S.erase i).filter (P i), W i j * X i j) ≤
      576 * ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (Q i), W i j * D i j := by
  calc
    _ ≤ 576 * ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (P i), W i j * D i j := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      by_cases h : W i j = 0
      · simp [h]
      · calc
          _ ≤ W i j * (576 * D i j) := mul_le_mul_of_nonneg_left (hx i hi j hj'.1 hj'.2 h) (hw i j)
          _ = _ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨hj', hp⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hj', hsub i hi j hj' hp⟩
      · intro j _ _
        exact mul_nonneg (hw i j) (hd i j)

/-- The factor left by the direct-pair sum is absorbed by the uniform power saving. -/
theorem pth_direct_gain (C : ℝ) (m : ℕ) : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
    ∀ L : Restart N, 0 ≤ L.I.h → 576 * (C * logScale N ^ m * L.I.h) ≤ tiny L (1/100) := by
  let a := 100315 * eta - 1/100
  have ha : 0 < a := by norm_num [a, eta]
  obtain ⟨N₀, hN₀⟩ := pth_log_small (576*C) a m ha
  refine ⟨N₀, ?_⟩
  intro N hN hN₂ L hh
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : 0 < (N : ℝ)^a := Real.rpow_pos_of_pos hn _
  have hlog := (div_le_iff₀ hpow).mp (hN₀ N hN)
  have hscale : (N : ℝ)^a = (N : ℝ)^(-(1/100 : ℝ)) * likelihoodScale N := by
    unfold a likelihoodScale
    rw [← Real.rpow_add hn]
    congr 1
    ring
  calc
    _ = (576*C * logScale N ^ m) * L.I.h := by ring
    _ ≤ ((1/2) * (N : ℝ)^a) * L.I.h := mul_le_mul_of_nonneg_right hlog hh
    _ ≤ (N : ℝ)^a * L.I.h :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hpow.le (by norm_num)) hh
    _ = _ := by rw [hscale]; unfold tiny; ring

end ChaosF.Proofs
