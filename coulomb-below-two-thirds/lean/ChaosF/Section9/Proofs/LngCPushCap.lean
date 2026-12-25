module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section3.Proofs.ForestTwo

/-! The prescribed list count budget is a vanishing fraction of the prefix size. -/

@[expose] public section

namespace ChaosF.Proofs

open S9

/-- Small list lengths and means make the whole cap at most `θ * k` for large `N`. -/
theorem lngC_push_cap (P : Pm) (hκ : 0 < P.κ) (hC : 0 < P.C) (θ : ℝ) (hθ : 0 < θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ k l M : ℝ,
      likelihoodScale N ≤ k → l ≤ (N : ℝ) ^ (-(2 * P.κ)) * k →
      M ≤ (N : ℝ) ^ (-(2 * P.κ)) * k → cap (N := N) P l M ≤ θ * k := by
  obtain ⟨Np, hp⟩ := lp_absorb (3 * P.C / θ) P.κ hκ
  obtain ⟨Nl, hl⟩ := fo2_logScale_ge (3 * P.C / θ)
  refine ⟨max Np Nl, ?_⟩
  intro N hlarge hN k l M hk hlen hM
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hk₀ : 0 ≤ k := (Real.rpow_nonneg hNpos.le _ : 0 ≤ likelihoodScale N).trans hk
  have hpow : 0 < (N : ℝ) ^ P.κ := Real.rpow_pos_of_pos hNpos _
  have hlog : 0 < logScale N :=
    (div_pos (mul_pos (by norm_num) hC) hθ).trans_le (hl N (by omega))
  have hcp : P.C * (N : ℝ) ^ (-P.κ) ≤ θ / 3 := by
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ hpow]
    have h := (div_le_iff₀ hθ).mp (hp N (by omega))
    linarith only [h]
  have hcl : P.C / logScale N ≤ θ / 3 := by
    rw [div_le_iff₀ hlog]
    have h := (div_le_iff₀ hθ).mp (hl N (by omega))
    linarith only [h]
  have hlen' : l ≤ (N : ℝ) ^ (-P.κ) * k :=
    hlen.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)) hk₀)
  have hM' : (N : ℝ) ^ P.κ * M ≤ (N : ℝ) ^ (-P.κ) * k := by
    refine (mul_le_mul_of_nonneg_left hM hpow.le).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add hNpos, show P.κ + -(2 * P.κ) = -P.κ by ring]
  unfold cap
  calc
    _ ≤ P.C * ((N : ℝ) ^ (-P.κ) * k + k / logScale N + (N : ℝ) ^ (-P.κ) * k) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hlen'
        (div_le_div_of_nonneg_right hk hlog.le)) hM') hC.le
    _ = (P.C * (N : ℝ) ^ (-P.κ)) * k + (P.C / logScale N) * k +
        (P.C * (N : ℝ) ^ (-P.κ)) * k := by ring
    _ ≤ θ * k := by
      have hp' := mul_le_mul_of_nonneg_right hcp hk₀
      have hl' := mul_le_mul_of_nonneg_right hcl hk₀
      linarith only [hp', hl']

end ChaosF.Proofs
