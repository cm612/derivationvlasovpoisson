module

public import ChaosF.Section7.Proofs.PthExcessAggregate
public import ChaosF.Section7.Proofs.PthExcessSmall
public import ChaosF.Section7.Proofs.PthExcessOmittedBudget
public import ChaosF.Section7.Proofs.PthInnerGain

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

private theorem pth_excess_add {a b c d e x y z : ℝ}
    (h : 2 * (a * (b+c)) ≤ x) (h' : 2 * (d + a * e) ≤ y + z) :
    2 * (d + a * (b + c + e)) ≤ y + (z + x) := by linarith

theorem pth_excess_combine (A C Cf Cl D C₁ : ℝ) (ml mD m₂ : ℕ)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (hf : 0 ≤ Cf) (hd : 0 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∃ m N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ F : Pred, ∀ L : Restart N,
      L.Outer ∨ L.InnerL → L.I.Scales → 0 < L.I.h → 0 ≤ L.I.P →
      L.I.P ≤ Cl * logScale N ^ ml * pPlus L.I.h N → 0 ≤ Cl * logScale N ^ ml →
      0 ≤ C₁ * logScale N ^ m₂ → ∀ n : ℝ, 0 ≤ n →
      n ≤ (3 + 2 * |Cf|) * (C₁ * logScale N ^ m₂ * L.I.P) →
      let Λ := C₁ * logScale N^m₂
      let G := pth_excess_coef N Cf (Cl * logScale N^ml) (D * logScale N^mD)
      2 * (A * (8 * logScale N) * (8 * (1 + |Cf|) * Λ^2 * L.I.P * (Λ * sStar2 F.E N)) +
        A * (8 * logScale N) * pth_excess_shellCost F L C G Λ n) ≤
        (B * logScale N ^ m) * (L.I.P * sStar2 F.E N) + tiny L (1 / 60000) := by
  obtain ⟨B,hB,m,N₁,h₁⟩ := pth_excess_omitted_budget A C Cf Cl C₁ ml m₂ ha hc
  obtain ⟨N₂,h₂⟩ := pth_excess_small A C Cf Cl D C₁ ml mD m₂ ha hc hf hd
  obtain ⟨N₃,h₃⟩ := pth_inner_absorb 2 0 (by norm_num : (0:ℝ) < 1/30000)
  refine ⟨B,hB,m,N₁+N₂+N₃,?_⟩
  intro N hN hn F L hl hs hh hp hP hΛ₀ hΛ n hnn hnc Λ G
  refine (pth_excess_add (h₂ N (by omega) hn L hh hΛ₀ hΛ)
    (h₁ N (by omega) hn L hl hs hp hP hΛ F.E n hnn hnc)).trans (add_le_add le_rfl ?_)
  have ht := h₃ N (by omega) hn L hh.le (1/60000) (by norm_num)
  rw [pow_zero, mul_one] at ht
  have hle : tiny L (1/100) ≤ tiny L (1/30000) := by
    unfold tiny
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hh.le)
  linarith

end ChaosF.Proofs
