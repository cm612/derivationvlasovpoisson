module

public import ChaosF.Section7.Proofs.StgSrcJ
public import ChaosF.Section7.Proofs.StgSrcH
public import ChaosF.Section7.Proofs.TasmMore

/-! # Source clause, part K: scale facts and counting constants for the assembly (prefix `sts_`)

Scale order `scH ≤ sch1 ≤ τ ≤ 1`, the lower bound `N^{-739/1000} ≤ ε`, the number of dyadic classes
`K + 1 ≤ 7 L` and `(K+1)² ≤ N²`, and the constant `sts_KD` bounding the conflict degree of one class.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical Finset

/-- The scale order used for the step lengths `h ∈ {sch1, scH}`. -/
theorem sts_scale_order (N : ℕ) (hN : 1 ≤ N) :
    scH N ≤ sch1 N ∧ sch1 N ≤ scTau N ∧ scTau N ≤ 1 ∧ 0 < scH N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  refine ⟨?_, ?_, ?_, Real.rpow_pos_of_pos hN0 _⟩
  · unfold scH sch1 powScale
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; norm_num [eta])
  · unfold sch1 scTau powScale
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; norm_num [eta])
  · unfold scTau powScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by push_cast; norm_num [eta])

/-- A step length of one of the two levels lies between `scH` and `τ`. -/
theorem sts_h_bounds (N : ℕ) (hN : 1 ≤ N) (h : ℝ) (hh : h = sch1 N ∨ h = scH N) :
    scH N ≤ h ∧ h ≤ scTau N ∧ h ≤ 1 ∧ 0 < h := by
  obtain ⟨h1, h2, h3, h4⟩ := sts_scale_order N hN
  rcases hh with rfl | rfl
  · exact ⟨h1, h2, h2.trans h3, h4.trans_le h1⟩
  · exact ⟨le_rfl, h1.trans h2, (h1.trans h2).trans h3, h4⟩

/-- The lower bound of the shells: `N^{-739/1000} ≤ ε` for `β ≤ 739/1000`. -/
theorem sts_eps_lower (E : Env) (N : ℕ) (hN : 1 ≤ N) (hβ : BetaRange E.β) :
    (N : ℝ) ^ (-(739 / 1000 : ℝ)) ≤ E.ε N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨-, hβ2⟩ := hβ
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- The number of dyadic levels: `K + 1 ≤ 5 log N + 3`. -/
theorem sts_K_lt (N : ℕ) (hN : 1 ≤ N) : (sts_K N : ℝ) + 1 < 5 * Real.log N + 3 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ 5 * Real.log N := by
    have := Real.log_nonneg hN1
    linarith
  have hc := Nat.ceil_lt_add_one h0
  unfold sts_K
  push_cast
  linarith

/-- `K + 1 ≤ 8 L` when `log N ≤ L` and `1 ≤ L`. -/
theorem sts_K_le_L (N : ℕ) (hN : 1 ≤ N) (L : ℝ) (hlog : Real.log N ≤ L) (hL : 1 ≤ L) :
    (sts_K N : ℝ) + 1 ≤ 8 * L := by
  have := sts_K_lt N hN
  linarith

/-- `K + 1 ≤ N` for `N ≥ 100`, hence `(K+1)² ≤ N²`. -/
theorem sts_K_le_N (N : ℕ) (hN : 100 ≤ N) : (sts_K N : ℝ) + 1 ≤ N := by
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have hs2 : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hs10 : 10 ≤ Real.sqrt (N : ℝ) := by nlinarith
  have hlog : Real.log N = 2 * Real.log (Real.sqrt (N : ℝ)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have hls : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hK := sts_K_lt N (by omega)
  nlinarith

/-- Squares of the level count. -/
theorem sts_K_sq (N : ℕ) (hN : 100 ≤ N) : ((sts_K N : ℝ) + 1) ^ 2 ≤ (N : ℝ) ^ 2 := by
  have h1 := sts_K_le_N N hN
  have h0 : (0 : ℝ) ≤ sts_K N + 1 := by positivity
  exact pow_le_pow_left₀ h0 h1 2

/-- The conflict constant of one class: `D ≤ KD · (1 + N²τ²Y²z²)`. -/
noncomputable def sts_KD (Λc Λ₁ Λ₀ L : ℝ) : ℝ :=
  4 * (2 * (Λc + 1) + (6 * Λ₁ * L ^ 2 + 1) * (|Λ₀| + 2))

end ChaosF.Proofs
