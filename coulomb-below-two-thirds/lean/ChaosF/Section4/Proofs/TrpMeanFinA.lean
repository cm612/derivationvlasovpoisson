module
public import ChaosF.Section4.Proofs.TrpPassN

/-! # `trp_mean_stmt`: numerical helpers (power scale `trpPw`, absorption, sums; helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter Topology

/-- The power `N^{a η}`, with exponents counted in units of `η = 10⁻⁶`. -/
noncomputable def trpPw (N : ℕ) (a : ℝ) : ℝ := (N : ℝ) ^ (a * eta)

theorem trpPw_mul {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) : trpPw N a * trpPw N b = trpPw N (a + b) := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold trpPw
  rw [← Real.rpow_add hx0]
  congr 1; ring

theorem trpPw_le {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (h : a ≤ b) : trpPw N a ≤ trpPw N b := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  unfold trpPw
  exact Real.rpow_le_rpow_of_exponent_le hx1 (mul_le_mul_of_nonneg_right h (by have := trp_eta_pos; linarith))

theorem trpPw_pos {N : ℕ} (hN : 2 ≤ N) (a : ℝ) : 0 < trpPw N a := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold trpPw; exact Real.rpow_pos_of_pos hx0 _

theorem trpPw_zero {N : ℕ} : trpPw N 0 = 1 := by simp [trpPw]

theorem trpPw_neg {N : ℕ} (hN : 2 ≤ N) (a : ℝ) : trpPw N (-a) = (trpPw N a)⁻¹ := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold trpPw
  rw [← Real.rpow_neg hx0.le]
  congr 1; ring

theorem trpPw_pow {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (a : ℝ) : trpPw N a ^ n = trpPw N (n * a) := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold trpPw
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
  congr 1; push_cast; ring

theorem trpPw_rpow {N : ℕ} (hN : 2 ≤ N) (r a : ℝ) : trpPw N a ^ r = trpPw N (r * a) := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold trpPw
  rw [← Real.rpow_mul hx0.le]
  congr 1; ring

theorem trpPw_sqrt {N : ℕ} (hN : 2 ≤ N) (a : ℝ) : √(trpPw N a) = trpPw N (a / 2) := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold trpPw
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
  congr 1; ring

theorem trpPw_million {N : ℕ} : trpPw N 1000000 = N := by
  unfold trpPw
  rw [show (1000000 : ℝ) * eta = 1 by norm_num [eta], Real.rpow_one]

/-- A constant is absorbed by a positive power of `N` for large `N`. -/
theorem trpPw_absorb (K δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1000000) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K ≤ trpPw N δ := by
  have he := trp_eta_pos
  obtain ⟨N₀, h⟩ := trp_L_pow 0 (δ * eta / 2) (by positivity) (by norm_num [eta]; linarith) K
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have := h N hN hN2
  unfold trpPw
  simpa [show 2 * (δ * eta / 2) = δ * eta by ring] using this

/-- Polylogarithmic factors are absorbed by the power `N^{3825 η}`. -/
theorem trpPw_logabs (K : ℝ) (J : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K * logScale N ^ J ≤ trpPw N 3825 :=
  let ⟨N₀, h⟩ := trp_num_final J K
  ⟨N₀, fun N hN hN2 => h N hN hN2⟩

/-- The elementary bound `s ≤ 1 + s²` gives `∑ s ≤ |D| + ∑ s²`. -/
theorem trp_sum_le_card_add_sq {ι : Type*} (D : Finset ι) (s : ι → ℝ) :
    ∑ i ∈ D, s i ≤ (D.card : ℝ) + ∑ i ∈ D, s i ^ 2 := by
  calc ∑ i ∈ D, s i ≤ ∑ i ∈ D, (1 + s i ^ 2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (s i - 1 / 2)]
    _ = (D.card : ℝ) + ∑ i ∈ D, s i ^ 2 := by simp [Finset.sum_add_distrib]

end ChaosF.Proofs
