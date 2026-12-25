module

public import ChaosF.Section4.Proofs.RunBlockB

/-! # Part F, Section 3, piece 2 (C): the time grid, good sets at one time, the deterministic block -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal
open ChaosF ChaosF.S3

theorem run_rpow_le_nat {N : ℕ} (hN1 : (1 : ℝ) ≤ N) {r : ℝ} {k : ℕ} (hr : r ≤ k) :
    (N : ℝ) ^ r ≤ (N : ℝ) ^ k := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hN1 hr

theorem run_grid_card (T : ℝ) (hT : 0 < T) (𝒵 : Finset ℝ) :
    ∃ mt : ℕ, ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → ((runGrid T N 𝒵).card : ℝ) ≤ (N : ℝ) ^ mt := by
  refine ⟨⌈-eH⌉₊ + ⌈runK2 𝒵⌉₊ + 1, ⌈(T + 2) * (1 + 3 * (𝒵.card : ℝ))⌉₊ + 2, fun N hN hN2 => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨hLpos, hLle, hTL⟩ := run_blockLen_le hT hN2
  set E1 : ℕ := ⌈-eH⌉₊ with hE1
  set E2 : ℕ := ⌈runK2 𝒵⌉₊ with hE2
  have hs : 0 < sc eH N := by
    unfold sc; exact Real.rpow_pos_of_pos hN0 _
  -- the number of block starts
  have hc0 : (0 : ℝ) ≤ T / sc eH N := (div_pos hT hs).le
  have hceil : ((⌈T / sc eH N⌉₊ : ℕ) : ℝ) ≤ T / sc eH N + 1 := (Nat.ceil_lt_add_one hc0).le
  have hinv : T / sc eH N ≤ T * (N : ℝ) ^ (E1 : ℝ) := by
    have h1 : (N : ℝ) ^ (-eH) = (sc eH N)⁻¹ := by
      unfold sc; rw [Real.rpow_neg hN0.le]
    have h2 : (N : ℝ) ^ (-eH) ≤ (N : ℝ) ^ (E1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      rw [hE1]; exact Nat.le_ceil _
    rw [div_eq_mul_inv, ← h1]
    exact mul_le_mul_of_nonneg_left h2 hT.le
  have hE1pos : (1 : ℝ) ≤ (N : ℝ) ^ (E1 : ℝ) := Real.one_le_rpow hN1 (by positivity)
  have hLb : ((⌈T / blockLen T N⌉₊ + 1 : ℕ) : ℝ) ≤ (T + 2) * (N : ℝ) ^ (E1 : ℝ) := by
    rw [hTL, Nat.ceil_natCast]
    push_cast
    nlinarith
  have hE2pos : (1 : ℝ) ≤ (N : ℝ) ^ (E2 : ℝ) := Real.one_le_rpow hN1 (by positivity)
  have hK2 : runK2 𝒵 ≥ 0 := Finset.sum_nonneg (fun x _ => abs_nonneg _)
  have hMz : ((⌈(N : ℝ) ^ runK2 𝒵⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ (E2 : ℝ) := by
    have h1 : (N : ℝ) ^ runK2 𝒵 ≤ (N : ℝ) ^ (E2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      rw [hE2]; exact Nat.le_ceil _
    have h2 := Nat.ceil_lt_add_one (Real.rpow_nonneg hN0.le (runK2 𝒵))
    push_cast
    nlinarith
  -- the cardinality of the grid
  have hcard : (runGrid T N 𝒵).card ≤ (⌈T / blockLen T N⌉₊ + 1) + (⌈T / blockLen T N⌉₊ + 1) * (𝒵.card * (⌈(N : ℝ) ^ runK2 𝒵⌉₊ + 1)) := by
    unfold runGrid
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.card_image_le).trans ?_
      simp
    · refine (Finset.card_image_le).trans ?_
      simp [Finset.card_product]
  have hcardR : ((runGrid T N 𝒵).card : ℝ) ≤ ((⌈T / blockLen T N⌉₊ + 1 : ℕ) : ℝ) + ((⌈T / blockLen T N⌉₊ + 1 : ℕ) : ℝ) * ((𝒵.card : ℝ) * ((⌈(N : ℝ) ^ runK2 𝒵⌉₊ + 1 : ℕ) : ℝ)) := by
    exact_mod_cast hcard
  set Lb : ℝ := ((⌈T / blockLen T N⌉₊ + 1 : ℕ) : ℝ) with hLbdef
  set Mz : ℝ := ((⌈(N : ℝ) ^ runK2 𝒵⌉₊ + 1 : ℕ) : ℝ) with hMzdef
  have hLb0 : 0 ≤ Lb := by positivity
  have hMz0 : 0 ≤ Mz := by positivity
  have hZ0 : (0 : ℝ) ≤ 𝒵.card := by positivity
  -- combine: card ≤ C N^{E1+E2}
  have e' : (N : ℝ) ^ (E1 + E2 : ℕ) = (N : ℝ) ^ (E1 : ℝ) * (N : ℝ) ^ (E2 : ℝ) := by
    rw [← Real.rpow_natCast]; push_cast; rw [Real.rpow_add hN0]
  have hfin : ((runGrid T N 𝒵).card : ℝ) ≤ (T + 2) * (1 + 3 * (𝒵.card : ℝ)) * ((N : ℝ) ^ (E1 : ℝ) * (N : ℝ) ^ (E2 : ℝ)) := by
    have hMzle : Mz ≤ 3 * (N : ℝ) ^ (E2 : ℝ) := hMz
    have hprod : Lb * (𝒵.card * Mz) ≤ (T + 2) * (N : ℝ) ^ (E1 : ℝ) * ((𝒵.card : ℝ) * (3 * (N : ℝ) ^ (E2 : ℝ))) := by
      apply mul_le_mul hLb (mul_le_mul_of_nonneg_left hMzle hZ0) (by positivity) (by positivity)
    have hT2 : (0 : ℝ) ≤ (T + 2) := by linarith
    have h3 : (1 : ℝ) + 3 * (𝒵.card : ℝ) * (N : ℝ) ^ (E2 : ℝ) ≤ (1 + 3 * (𝒵.card : ℝ)) * (N : ℝ) ^ (E2 : ℝ) := by
      nlinarith
    have h4 : (T + 2) * (N : ℝ) ^ (E1 : ℝ) * ((1 : ℝ) + 3 * (𝒵.card : ℝ) * (N : ℝ) ^ (E2 : ℝ)) ≤
        (T + 2) * (1 + 3 * (𝒵.card : ℝ)) * ((N : ℝ) ^ (E1 : ℝ) * (N : ℝ) ^ (E2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hT2 (by positivity : (0:ℝ) ≤ (N : ℝ) ^ (E1 : ℝ)))
      nlinarith
    nlinarith
  -- absorb the constant
  have hC : (T + 2) * (1 + 3 * (𝒵.card : ℝ)) ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil ((T + 2) * (1 + 3 * (𝒵.card : ℝ)))
    have h2 : ((⌈(T + 2) * (1 + 3 * (𝒵.card : ℝ))⌉₊ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hP0 : 0 ≤ (N : ℝ) ^ (E1 : ℝ) * (N : ℝ) ^ (E2 : ℝ) := by positivity
  calc ((runGrid T N 𝒵).card : ℝ) ≤ (T + 2) * (1 + 3 * (𝒵.card : ℝ)) * ((N : ℝ) ^ (E1 : ℝ) * (N : ℝ) ^ (E2 : ℝ)) := hfin
    _ ≤ (N : ℝ) * ((N : ℝ) ^ (E1 : ℝ) * (N : ℝ) ^ (E2 : ℝ)) := mul_le_mul_of_nonneg_right hC hP0
    _ = (N : ℝ) ^ (E1 + E2 + 1) := by
        rw [← e', pow_succ, mul_comm]

end ChaosF.Proofs

end
