module

public import ChaosF.Section9.Proofs.LngAVisitOne

/-! # Polynomial loss for the two-visit catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

lemma lngA_two_scale (κ C B : ℝ) (hk : 0 < κ) (hc : 1 ≤ C) (hb : 0 < B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      (N : ℝ) ^ (-κ) ≤ 1/8 ∧
      ∀ M M' p d q L R : ℝ, 0 ≤ M → 0 ≤ M' → 0 ≤ d → d ≤ 1 → 0 ≤ L → 0 ≤ R →
      L ≤ N → R ≤ N →
      (N : ℝ) * M' ≤ 1024 * M + (N * ((N : ℝ) ^ (9 * ⌈κ⌉₊ + 10))⁻¹) * (L * R) →
      p ≤ B * ((N : ℝ) ^ (κ / 20) + 1) ^ 2 * M' →
      q ≤ C * d * (N * p) →
      (N : ℝ) ^ (κ / 2) * q ≤ (N : ℝ) ^ κ * (d * M) + 1 := by
  obtain ⟨N₁,h₁⟩ := lngA_one_absorb (C := 32 * C * B) hk
  obtain ⟨N₂,h₂⟩ := sp_absorb 8 κ hk
  refine ⟨N₁ + N₂, ?_⟩
  intro N hn hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : (0 : ℝ) < N := zero_lt_one.trans_le hN'
  have hc' := zero_lt_one.trans_le hc
  constructor
  · rw [Real.rpow_neg hn'.le, one_div]
    exact inv_anti₀ (by norm_num) (h₂ N (by omega))
  intro M M' p d q L R hM hM' hd hd' hL hR hLN hRN hm hp hq
  let K := (N : ℝ) ^ (κ/20)
  let A := (N : ℝ) ^ (κ/2) * (C * B * (K+1)^2)
  have hK : 1 ≤ K := Real.one_le_rpow hN' (by positivity)
  have hA : 0 ≤ A := by unfold A; positivity
  have hscale : A * 1024 ≤ (N : ℝ) ^ κ := by
    have hpow : (K+1)^2 ≤ 4 * K^4 := by
      have hstep := pow_le_pow_left₀ (by linarith : 0 ≤ K+1) (by linarith : K+1 ≤ 2*K) 2
      nlinarith [pow_le_pow_right₀ hK (by decide : 2 ≤ 4)]
    have he := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (N : ℝ) ^ (κ/2) * C * B)
    refine le_trans ?_ (h₁ N (by omega) hN)
    unfold A K at *
    linarith only [he]
  let e := 9 * ⌈κ⌉₊ + 10
  have hpow : (N : ℝ) ^ κ * (N : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) ^ e := by
    have hk' := Nat.le_ceil κ
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hn', ← Real.rpow_natCast (N : ℝ) e]
    apply Real.rpow_le_rpow_of_exponent_le hN'
    unfold e
    push_cast
    linarith
  have hsmall : A * d * (N * ((N : ℝ) ^ e)⁻¹ * (L * R)) ≤ 1 := by
    have hle : A * d ≤ (N : ℝ) ^ κ :=
      (mul_le_of_le_one_right hA hd').trans (by linarith)
    calc
      _ ≤ (N : ℝ) ^ κ * (N * ((N : ℝ) ^ e)⁻¹ * ((N : ℝ) * N)) := by gcongr
      _ = ((N : ℝ) ^ κ * (N : ℝ) ^ 3) / (N : ℝ) ^ e := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr hpow
  calc
    _ ≤ (N : ℝ) ^ (κ / 2) * (C * d * (N * (B * (K+1)^2 * M'))) :=
      mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (by positivity))) (by positivity)
    _ = A * d * (N * M') := by unfold A; ring
    _ ≤ A * d * (1024 * M + (N * ((N : ℝ) ^ e)⁻¹) * (L * R)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      refine add_le_add ?_ hsmall
      exact le_trans (le_of_eq (by ring : A * d * (1024 * M) = A * 1024 * (d * M)))
        (mul_le_mul_of_nonneg_right hscale (by positivity))

end ChaosF.Proofs
