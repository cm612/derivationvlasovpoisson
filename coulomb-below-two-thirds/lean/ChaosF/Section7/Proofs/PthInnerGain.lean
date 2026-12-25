module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Absorbing logarithmic losses in the inner comparison -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

theorem pth_inner_absorb (C : ℝ) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ L : Restart N, 0 ≤ L.I.h →
      ∀ d : ℝ, d ≤ c / 2 → C * logScale N ^ m * tiny L c ≤ tiny L d := by
  obtain ⟨N₀,h⟩ := pth_log_small C (c/2) m (half_pos hc)
  refine ⟨N₀,fun N hN hn L hh d hd => ?_⟩
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0:ℝ) < N := by linarith
  have hq : C * logScale N ^ m ≤ (N:ℝ) ^ (c/2) :=
    (div_le_one (Real.rpow_pos_of_pos hp _)).mp ((h N hN).trans (by norm_num))
  unfold tiny
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold likelihoodScale; positivity)
  refine (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (N:ℝ)^(-c))).trans ?_
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

theorem pth_inner_product {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (a b : ℕ)
    {N : ℕ} (hN : 2 ≤ N) :
    A * logScale N ^ a * (A * logScale N ^ a + B * logScale N ^ b) ≤
      (A * (A+B)) * logScale N ^ (a+(a+b)) := by
  have hl := st_logScale_one hN
  have hl₀ : 0 ≤ logScale N := zero_le_one.trans hl
  rw [pow_add (logScale N) a (a+b), mul_mul_mul_comm A (A+B)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hA.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) hB.le)

end ChaosF.Proofs
