module

public import ChaosF.Section9.Proofs.LngCPushLevels
public import ChaosF.Section7.Proofs.PthScales

/-! # Per-level counting at the moderate threshold -/

@[expose] public section

namespace ChaosF.Proofs

open S9

theorem lngC_mod_log (P : Pm) (hκ : 0 < P.κ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → logScale N ≤ (N : ℝ) ^ P.κ := by
  obtain ⟨N₀,h⟩ := pth_log_small 1 P.κ 1 hκ
  refine ⟨N₀,?_⟩
  intro N hn hN
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hp P.κ)).mp (h N hn)
  simpa only [one_mul,pow_one] using hh.trans (mul_le_of_le_one_left (by positivity) (by norm_num))

theorem lngC_mod_small {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hκ : 0 < P.κ)
    (hl : logScale N ≤ (N : ℝ) ^ P.κ) (K : ℝ) (hK : 0 ≤ K) :
    (N : ℝ) ^ (-(3 * P.κ)) * K ≤ K / logScale N ∧
    (N : ℝ) ^ P.κ * ((N : ℝ) ^ (-(3 * P.κ)) * K) ≤ K / logScale N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog := zero_lt_one.trans_le (st_logScale_one hN)
  have h0 := zero_lt_one.trans_le hn
  have h (b : ℝ) (hb : b ≤ -P.κ) : (N : ℝ) ^ b * K ≤ K / logScale N := by
    calc
      _ ≤ (N : ℝ) ^ (-P.κ) * K :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn hb) hK
      _ = K / (N : ℝ) ^ P.κ := by rw [Real.rpow_neg h0.le,div_eq_mul_inv,mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_left hK hlog hl
  rw [← mul_assoc, ← Real.rpow_add h0]
  exact ⟨h _ (by linarith), h _ (by linarith)⟩

theorem lngC_mod_cap {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hC : 0 < P.C)
    (K l M A : ℝ) (hp : likelihoodScale N ≤ K) (hl : l ≤ A * (K / logScale N))
    (hm : (N : ℝ) ^ P.κ * M ≤ K / logScale N) :
    cap (N := N) P l M ≤ P.C * (A + 2) * (K / logScale N) := by
  have h := div_le_div_of_nonneg_right hp (zero_le_one.trans (st_logScale_one hN))
  unfold cap
  rw [mul_assoc P.C]
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

theorem lngC_mod_final_card {N : ℕ} (hN : 2 ≤ N) (P : Pm)
    (hκ : 0 < P.κ) (hl : logScale N ≤ (N : ℝ) ^ P.κ)
    (D : S3.Block N) (D' x : ℝ) (L : Finset S3.VisitTest)
    (hL : FinalList P D D' x L) (hK : 0 ≤ D.k * (S3.sc xD N / D')) :
    (L.card : ℝ) ≤ D.k * (S3.sc xD N / D') / logScale N :=
  hL.card.trans (lngC_mod_small hN P hκ hl _ hK).1

end ChaosF.Proofs
