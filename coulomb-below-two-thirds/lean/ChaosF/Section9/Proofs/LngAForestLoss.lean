module

public import ChaosF.Section3.Proofs.MeetProb

/-! # Part F, Section 9: summing the forest masses over the bounded group sizes -/

@[expose] public section

namespace ChaosF.Proofs

open scoped ENNReal

lemma lngA_floss (κ C B : ℝ) (hk : 0 < κ) (hc : 0 < C) (hb : 0 < B) (m₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 0 ≤ M →
      (N : ℝ) * M ≤ 128 * (N : ℝ) ^ (-(2 * κ)) →
      let K := (N : ℝ) ^ (κ / 20)
      ∑ s ∈ Finset.range m₀, (N : ℝ≥0∞) ^ (s + 1) *
        (ENNReal.ofReal (C * (K + 1) ^ 7 * M) * (ENNReal.ofReal (B / N)) ^ s) ≤
          ENNReal.ofReal (S3.sc (-κ) N) := by
  let A := ∑ s ∈ Finset.range m₀, B ^ s
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => pow_nonneg hb.le _
  obtain ⟨N₀, hN₀⟩ := sp_absorb (128 * 128 * C * A) (13 * κ / 20) (by linarith)
  refine ⟨N₀, ?_⟩
  intro N hN hN2 M hM hNM K
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hK : 1 ≤ K := Real.one_le_rpow hN1 (by positivity)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hroot : 0 ≤ C * (K + 1) ^ 7 * M := by positivity
  have hedge : 0 ≤ B / (N : ℝ) := by positivity
  have hrad : (K + 1) ^ 7 ≤ 128 * K ^ 7 := by
    calc
      _ ≤ (2 * K) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := by ring
  have hkpow : K ^ 7 = (N : ℝ) ^ (7 * κ / 20) := by
    change ((N : ℝ) ^ (κ / 20)) ^ 7 = _
    rw [← Real.rpow_mul_natCast hNpos.le]
    congr 1
    push_cast
    ring
  have hterm (s : ℕ) :
      (N : ℝ≥0∞) ^ (s + 1) *
        (ENNReal.ofReal (C * (K + 1) ^ 7 * M) * (ENNReal.ofReal (B / N)) ^ s) =
      ENNReal.ofReal (((N : ℝ) * M) * (C * (K + 1) ^ 7) * B ^ s) := by
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_pow hedge,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg N), ← ENNReal.ofReal_mul hroot,
      ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) _)]
    have hcancel : (N : ℝ) ^ (s + 1) * (B / N) ^ s = (N : ℝ) * B ^ s := by
      rw [pow_succ, div_pow]
      field_simp [hNpos.ne']
    congr 1
    calc
      _ = (C * (K + 1) ^ 7 * M) * ((N : ℝ) ^ (s + 1) * (B / N) ^ s) := by ring
      _ = _ := by rw [hcancel]; ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  change (N * M) * (C * (K + 1) ^ 7) * A ≤ S3.sc (-κ) N
  have hCR : C * (K + 1) ^ 7 ≤ C * (128 * K ^ 7) := mul_le_mul_of_nonneg_left hrad hc.le
  calc
    _ ≤ (128 * (N : ℝ) ^ (-(2 * κ))) * (C * (128 * K ^ 7)) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul hNM hCR (by positivity) (by positivity)) hA
    _ = (128 * 128 * C * A) * ((N : ℝ) ^ (-(2 * κ)) * (N : ℝ) ^ (7 * κ / 20)) := by
      rw [hkpow]
      ring
    _ ≤ (N : ℝ) ^ (13 * κ / 20) * ((N : ℝ) ^ (-(2 * κ)) * (N : ℝ) ^ (7 * κ / 20)) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = S3.sc (-κ) N := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      unfold S3.sc
      congr 1
      ring

end ChaosF.Proofs
