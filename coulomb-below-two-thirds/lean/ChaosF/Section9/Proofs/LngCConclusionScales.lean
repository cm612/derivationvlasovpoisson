module

public import ChaosF.Section9.Proofs.LongParams

/-! # Absorbing fixed constants in the entry budget -/

@[expose] public section

namespace ChaosF.Proofs

open S9

theorem lngC_conc_scales (P : Pm) (hγ : 0 < P.γ) (a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ k : ℝ, likelihoodScale N ≤ k →
      (P.m₀ : ℝ) ≤ k / 2 ∧
      (P.m₀ : ℝ) * ((N : ℝ) ^ (-a) * k) ≤ P.γ / 4 * k ∧
      (N : ℝ) ^ (-a) * k ≤ P.γ / 4 * k := by
  obtain ⟨Nm, hm⟩ := lp_absorb (2 * (P.m₀ : ℝ)) (100315 * eta) (by norm_num [eta])
  obtain ⟨Na, hNa⟩ := lp_absorb (4 * ((P.m₀ : ℝ) + 1) / P.γ) a ha
  refine ⟨Nm + Na, ?_⟩
  intro N hN₀ hN k hk
  have hmk : 2 * (P.m₀ : ℝ) ≤ k := (hm N (by omega)).trans hk
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk₀ : 0 ≤ k := (Real.rpow_nonneg hp.le _).trans hk
  have hpow : 0 < (N : ℝ) ^ a := Real.rpow_pos_of_pos hp _
  have hsmall : ((P.m₀ : ℝ) + 1) * (N : ℝ) ^ (-a) ≤ P.γ / 4 := by
    rw [Real.rpow_neg hp.le, ← div_eq_mul_inv]
    have h := (div_le_iff₀ hγ).mp (hNa N (by omega))
    exact (div_le_iff₀ hpow).mpr (by linarith)
  have hbudget := mul_le_mul_of_nonneg_right hsmall hk₀
  have hterm : 0 ≤ (N : ℝ) ^ (-a) * k := mul_nonneg (Real.rpow_nonneg hp.le _) hk₀
  have hterm' : 0 ≤ (P.m₀ : ℝ) * ((N : ℝ) ^ (-a) * k) :=
    mul_nonneg (Nat.cast_nonneg _) hterm
  rw [mul_assoc, add_mul, one_mul] at hbudget
  exact ⟨by linarith, by linarith, by linarith⟩

end ChaosF.Proofs
