module

public import ChaosF.Section7.Proofs.TasmScale

/-! # Point B0 (1): the scale facts of the boundary estimate (Job STG, bdybrief B1)

`stg_scale_facts`: for `N` large, a height `h ≤ sch1 N` (both levels of a restart satisfy this) gives
`2 Cf τ ≤ b_f/32`, `2 R/τ ≤ b_f/16` and `R h/τ ≤ R_dir`, the three hypotheses of `stg_bdy_time`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S6 S7

/-- `N^j / N^k = N^(j-k)` for the scales `powScale`. -/
theorem stg_powScale_div (j k : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    powScale j N / powScale k N = powScale (j - k) N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold powScale
  rw [← Real.rpow_sub hN0]
  congr 1
  push_cast
  ring

/-- **Scale facts** (point B0 (1)). -/
theorem stg_scale_facts (Cf : ℝ) : ∃ N₀ : ℕ, ∀ (N : ℕ) (h : ℝ), N₀ ≤ N → h ≤ sch1 N →
    2 * Cf * scTau N ≤ scBf N / 32 ∧ 2 * (scRf N / scTau N) ≤ scBf N / 16 ∧
      scRf N * h / scTau N ≤ scRdir N := by
  obtain ⟨N₁, h1⟩ := tasm_pow_le (64 * |Cf|) (-100194) (-90000) (by norm_num)
  obtain ⟨N₂, h2⟩ := tasm_pow_le 32 (-401725) (-90000) (by norm_num)
  obtain ⟨N₃, h3⟩ := tasm_pow_le 1 (-119389) (-78393) (by norm_num)
  refine ⟨N₁ + N₂ + N₃ + 1, fun N h hN hh => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have e1 := h1 N (by omega)
  have e2 := h2 N (by omega)
  have e3 := h3 N (by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτe : scTau N = powScale (-100194) N := rfl
  have hbe : scBf N = powScale (-90000) N := rfl
  have hRe : scRf N = powScale (-501919) N := rfl
  have hDe : scRdir N = scRf N * powScale (-78393) N := rfl
  have hq : scRf N / scTau N = powScale (-401725) N := by
    rw [hRe, hτe, stg_powScale_div _ _ N hN1]; norm_num
  have hs : sch1 N / scTau N = powScale (-119389) N := by
    rw [show sch1 N = powScale (-219583) N from rfl, hτe, stg_powScale_div _ _ N hN1]; norm_num
  have hbpos : 0 ≤ scBf N := (Real.rpow_pos_of_pos hN0 _).le
  have hRpos : 0 ≤ scRf N := (Real.rpow_pos_of_pos hN0 _).le
  refine ⟨?_, ?_, ?_⟩
  · have hA : 2 * Cf * scTau N ≤ 2 * |Cf| * scTau N :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cf]) hτ.le
    have hB : 64 * |Cf| * scTau N ≤ scBf N := by
      rw [hτe, hbe]; exact e1
    linarith
  · rw [hq, hbe]
    linarith
  · have hdiv : h / scTau N ≤ sch1 N / scTau N := div_le_div_of_nonneg_right hh hτ.le
    have hmul : scRf N * h / scTau N = scRf N * (h / scTau N) := by ring
    rw [hmul, hDe]
    apply mul_le_mul_of_nonneg_left _ hRpos
    rw [hs] at hdiv
    have e3' : powScale (-119389) N ≤ powScale (-78393) N := by simpa using e3
    linarith

end ChaosF.Proofs
