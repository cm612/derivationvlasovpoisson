module

public import ChaosF.Section9.Proofs.LngAVisitOne

/-! # Absorbing the two tolerances in the partner count -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

lemma lngA_partner_scale (κ C B A : ℝ) (hk : 0 < κ) (hc : 1 ≤ C) (hb : 0 < B) (ha : 0 < A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      let K := (N : ℝ) ^ (κ / 20)
      ∀ p q d M H y V r U : ℝ, 0 ≤ M → 0 ≤ H → 0 ≤ d → 0 ≤ p →
        0 ≤ y → 0 ≤ V → 0 ≤ r → 0 ≤ U → r ≤ 2*y → U ≤ 2*V →
        p ≤ B * K^4 * (128 * M) →
        q ≤ C * d * ((N : ℝ)^2 * (p * (A * H * (K*r)^2 * (2*K*U)^4))) →
        (N : ℝ) ^ (κ / 4) * q ≤ (N : ℝ) ^ κ * (d * ((N * M) * (N * H * y^2 * V^4))) := by
  obtain ⟨N₀,h₀⟩ := sp_absorb (131072 * C * B * A) (κ / 4) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hn hN K p q d M H y V r U hM hH hd hp hy hV hr hU hry hUV hB hq
  have hn' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hC := zero_lt_one.trans_le hc
  have hK : 0 < K := Real.rpow_pos_of_pos hn' _
  have hR := pow_le_pow_left₀ (mul_nonneg hK.le hr) (mul_le_mul_of_nonneg_left hry hK.le) 2
  have hW := pow_le_pow_left₀ (mul_nonneg (by positivity : 0 ≤ 2*K) hU)
    (mul_le_mul_of_nonneg_left hUV (by positivity)) 4
  have hstep : q ≤ C * d * ((N : ℝ)^2 * ((B * K^4 * (128*M)) *
      (A * H * (K*(2*y))^2 * (2*K*(2*V))^4))) := by
    refine hq.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      (by positivity))
    exact mul_le_mul hB (mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hW
      (by positivity) (by positivity)) (by positivity) (by positivity)
  have hpow : K ^ 10 = (N : ℝ) ^ (κ / 2) := by
    unfold K
    rw [← Real.rpow_mul_natCast hn'.le]
    congr 1
    push_cast
    ring
  let W := d * ((N * M) * (N * H * y^2 * V^4))
  have hw : 0 ≤ W := by unfold W; positivity
  have hq' : q ≤ (131072 * C * B * A) * K^10 * W := hstep.trans_eq (by unfold W; ring)
  rw [hpow] at hq'
  refine (mul_le_mul_of_nonneg_left (hq'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₀ N hn) (by positivity)) hw))
      (by positivity : 0 ≤ (N : ℝ) ^ (κ / 4))).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add hn', ← Real.rpow_add hn']
  change (N : ℝ) ^ _ * W = (N : ℝ) ^ κ * W
  congr 2
  ring

end ChaosF.Proofs
