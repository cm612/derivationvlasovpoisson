module

public import ChaosF.Section9.Proofs.LngBInhData
public import ChaosF.Section9.Proofs.LongParams

/-! # Part F, Section 9: power gain for the inherited score work (L11135–11152) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eW)
open S9 (xT lp_absorb)

theorem lngB_score_gain (CR C : ℝ) (_hr : 1 ≤ CR) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ D : Block N, BetaRange D.β →
      likelihoodScale N ≤ D.k → D.k ≤ CR * likelihoodScale N →
      C * (N : ℝ) ^ eta * Work.gain (lngB_inh_par D) N ≤
        (N : ℝ) ^ (-(10 * eta)) * (likelihoodScale N * sc xT N) := by
  obtain ⟨Nk, hk⟩ := lp_absorb CR (10 * eta) (by norm_num [eta])
  obtain ⟨Nc, hc⟩ := lp_absorb (2 * C) (20 * eta) (by norm_num [eta])
  refine ⟨max Nk Nc, ?_⟩
  intro N hN' hN D hβ hklo hkhi
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  let s := Work.s (lngB_inh_par D) N
  have hk₀ : 0 ≤ D.k := (Real.rpow_nonneg hn.le _).trans hklo
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hk' : D.k ≤ (N : ℝ) ^ (100325 * eta) := by
    calc
      _ ≤ CR * likelihoodScale N := hkhi
      _ ≤ (N : ℝ) ^ (10 * eta) * likelihoodScale N :=
        mul_le_mul_of_nonneg_right (hk N ((le_max_left _ _).trans hN')) (Real.rpow_nonneg hn.le _)
      _ = _ := by unfold likelihoodScale; rw [← Real.rpow_add hn]; congr 1; ring
  have hs : s ≤ (N : ℝ) ^ (-(130500 * eta)) := by
    change Real.sqrt (charge N / D.ε) ≤ _
    unfold charge Block.ε coreRadius
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hn, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]; linarith [hβ.2])
  have hfirst : D.k ^ (3 / 2 : ℝ) * sc eW N * s ≤ (N : ℝ) ^ (-(60285 * eta)) := by
    have hpow := Real.rpow_le_rpow hk₀ hk' (by norm_num : (0 : ℝ) ≤ 3 / 2)
    calc
      _ ≤ ((N : ℝ) ^ (100325 * eta)) ^ (3 / 2 : ℝ) * sc eW N * (N : ℝ) ^ (-(130500 * eta)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn.le _)) hs hs₀ (by unfold sc; positivity)
      _ ≤ _ := by
        unfold sc
        rw [← Real.rpow_mul hn.le, ← Real.rpow_add hn, ← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eW, eta])
  have hsecond : D.k ^ 2 * s ^ 2 ≤ (N : ℝ) ^ (-(60285 * eta)) := by
    calc
      _ ≤ ((N : ℝ) ^ (100325 * eta)) ^ 2 * ((N : ℝ) ^ (-(130500 * eta))) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hk₀ hk' 2) (pow_le_pow_left₀ hs₀ hs 2)
          (sq_nonneg _) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  change C * (N : ℝ) ^ eta * (D.k ^ (3 / 2 : ℝ) * sc eW N * s + D.k ^ 2 * s ^ 2) ≤ _
  calc
    _ ≤ C * (N : ℝ) ^ eta * ((N : ℝ) ^ (-(60285 * eta)) + (N : ℝ) ^ (-(60285 * eta))) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = (2 * C) * ((N : ℝ) ^ eta * (N : ℝ) ^ (-(60285 * eta))) := by ring
    _ ≤ (N : ℝ) ^ (20 * eta) * ((N : ℝ) ^ eta * (N : ℝ) ^ (-(60285 * eta))) :=
      mul_le_mul_of_nonneg_right (hc N ((le_max_right _ _).trans hN')) (by positivity)
    _ ≤ _ := by
      unfold likelihoodScale sc
      rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, eta])

#print axioms lngB_score_gain

end ChaosF.Proofs
