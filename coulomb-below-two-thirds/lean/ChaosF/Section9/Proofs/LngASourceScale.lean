module

public import ChaosF.Section9.Proofs.LngAVisitOne

/-! # Polynomial losses and the separation after rounding -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

lemma lngA_source_scale (κ A B : ℝ) (hk : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      let K := (N : ℝ) ^ (κ / 20)
      (K + 1) * (N : ℝ)^(-κ) ≤ 1 / 16 ∧
      ∀ p b M R : ℝ, 0 ≤ p → 0 ≤ b → 0 ≤ M → 0 ≤ R →
      p ≤ A * K ^ 6 * M → b ≤ B * K ^ 4 * R →
      (N : ℝ)^(κ / 4) * ((N : ℝ)^2 * (p*b)) ≤ (N : ℝ)^κ * ((N*M)*(N*R)) := by
  obtain ⟨N₁,h₁⟩ := sp_absorb 32 (19*κ/20) (by positivity)
  obtain ⟨N₂,h₂⟩ := sp_absorb (A*B) (κ/4) (by positivity)
  refine ⟨N₁+N₂,?_⟩
  intro N hn hN K
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' := zero_lt_one.trans_le hNr
  have hK : 1 ≤ K := Real.one_le_rpow hNr (by positivity)
  constructor
  · rw [Real.rpow_neg hn'.le,← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right (h₁ N (by omega)) (by positivity : 0 ≤ K)
    have hpow : (N : ℝ) ^ (19*κ/20) * K = (N : ℝ)^κ := by
      unfold K
      rw [← Real.rpow_add hn']
      congr 1
      ring
    linarith only [h,hpow,hK]
  intro p b M R hp hb hM hR hp' hb'
  have hpow : K ^ 10 = (N : ℝ) ^ (κ / 2) := by
    unfold K
    rw [← Real.rpow_mul_natCast hn'.le]
    congr 1
    push_cast
    ring
  have hpb : p*b ≤ (N : ℝ) ^ (κ / 4) * (N : ℝ) ^ (κ / 2) * (M * R) := by
    refine (mul_le_mul hp' hb' hb (hp.trans hp')).trans ?_
    rw [← hpow]
    exact le_trans (by exact le_of_eq (by ring) : _ ≤ A * B * K ^ 10 * (M * R))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₂ N (by omega)) (by positivity))
        (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpb (sq_nonneg (N : ℝ)))
    (by positivity : 0 ≤ (N : ℝ) ^ (κ/4))).trans_eq ?_
  have he : (N : ℝ) ^ κ = (N : ℝ) ^ (κ / 4) * ((N : ℝ) ^ (κ / 4) * (N : ℝ) ^ (κ / 2)) := by
    rw [← Real.rpow_add hn', ← Real.rpow_add hn']
    congr 1
    ring
  rw [he]
  ring

end ChaosF.Proofs
