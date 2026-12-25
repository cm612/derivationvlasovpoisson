module

public import ChaosF.Section9.Proofs.LngCTargetOne

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block VisitTest sc)
open S9

/-- Convert the one-speed catalogue bound into cardinality and length-speed bounds. -/
theorem lngC_target_mass {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N}
    {D' z U x : ℝ} {L : Finset VisitTest} (hL : lngC_Catalogue P D D' z U x L)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000000) (hβ : BetaRange D.β)
    (hk : 0 ≤ D.k) (hD' : 0 < D') (hlen : lngC_slabLen N z U * U = sc (xT - lngC_M) N) :
    (L.card : ℝ) ≤ sc (-5 * P.κ) N * (D.k * (sc xD N / D')) ∧
      (∑ τ ∈ L, τ.len * τ.U) ≤ sc (P.κ / 50) N *
        (D.k * (sc xD N / D') * (sc xT N * (charge N / D.ε) / sc xD N)) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hsc (s : ℝ) : 0 < sc s N := Real.rpow_pos_of_pos hp _
  have he : 0 < D.ε := Real.rpow_pos_of_pos hp _
  have hq : 0 ≤ charge N := by rw [charge]; positivity
  let S := sc (P.κ / 400) N * sc (xT - lngC_M) N
  have hS : 0 ≤ S := mul_nonneg (hsc _).le (hsc _).le
  have hcardScale :
      sc (P.κ / 100) N * (charge N / D.ε) * sc lngC_M N ≤ sc (-5 * P.κ) N * sc xD N := by
    unfold sc charge S3.Block.ε coreRadius
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hp]
    simp only [← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hn
    have hb := hβ.2
    have hκ₀ := hκ.2
    norm_num [lngC_M, eta]
    linarith
  constructor
  · calc
      _ ≤ sc (P.κ / 100) N * (D.k * (charge N / D.ε) * sc lngC_M N / D') := hL.card
      _ = (sc (P.κ / 100) N * (charge N / D.ε) * sc lngC_M N) * (D.k / D') := by ring
      _ ≤ (sc (-5 * P.κ) N * sc xD N) * (D.k / D') :=
        mul_le_mul_of_nonneg_right hcardScale (div_nonneg hk hD'.le)
      _ = _ := by ring
  · have hprod (τ : VisitTest) (hτ : τ ∈ L) : τ.len * τ.U = S := by
      obtain ⟨_, hℓ, hU, _⟩ := hL.tests τ hτ
      rw [hℓ, hU]
      dsimp only [S]
      rw [← hlen]
      ring
    have hmassScale : sc (P.κ / 100) N * sc lngC_M N * S ≤ sc (P.κ / 50) N * sc xT N := by
      unfold S sc
      simp only [← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn
      linarith [hκ.1]
    calc
      _ = ∑ _τ ∈ L, S := Finset.sum_congr rfl hprod
      _ = (L.card : ℝ) * S := by simp [nsmul_eq_mul]
      _ ≤ (sc (P.κ / 100) N * (D.k * (charge N / D.ε) * sc lngC_M N / D')) * S :=
        mul_le_mul_of_nonneg_right hL.card hS
      _ = (sc (P.κ / 100) N * sc lngC_M N * S) * (D.k * (charge N / D.ε) / D') := by ring
      _ ≤ (sc (P.κ / 50) N * sc xT N) * (D.k * (charge N / D.ε) / D') :=
        mul_le_mul_of_nonneg_right hmassScale (div_nonneg (mul_nonneg hk (div_nonneg hq he.le)) hD'.le)
      _ = _ := by field_simp [(hsc xD).ne']

end ChaosF.Proofs
