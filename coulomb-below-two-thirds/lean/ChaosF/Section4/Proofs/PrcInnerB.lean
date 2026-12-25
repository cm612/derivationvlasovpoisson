module

public import ChaosF.Section4.Proofs.PrcNum

/-! # Part F, Section 4: numerical inequalities for the inner prices (`S:prices`)

Scalar facts used in `PrcInner`: the exponent bounds `h N^{82800η} ≤ p` and `N h⁴ N^{82800η} ≤ p`
(with `h = scH N`, `p = likelihoodScale N`), the bound `Ω⁴ ≥ h⁵q²/(pε⁶)` for `Omega`, the
ordering `dPlus ≤ h` and `ε ≤ h` at the inner scale, `L ≥ 1`, and `2L²h ≤ 1/2` for large `N`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

lemma prc_powScale_pow4 (j : ℤ) (N : ℕ) : powScale j N ^ 4 = powScale (4 * j) N := by
  unfold powScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  push_cast
  ring

/-- `N^{10^6 η} = N`. -/
lemma prc_powScale_one (N : ℕ) : powScale 1000000 N = N := by
  unfold powScale eta
  rw [show ((1000000 : ℤ) : ℝ) * (1 / 1000000) = 1 by norm_num, Real.rpow_one]

/-- `h N^{82800η} ≤ p`, the bound used for `max₂`. -/
lemma prc_I_a {N : ℕ} (hN : 1 ≤ N) : scH N * powScale 82800 N ≤ likelihoodScale N := by
  unfold scH
  rw [prc_powScale_mul hN, likelihoodScale_eq]
  exact prc_powScale_mono hN (by norm_num)

/-- `N h⁴ N^{82800η} ≤ p`, the bound used for `max₃`. -/
lemma prc_I_b {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * scH N ^ 4 * powScale 82800 N ≤ likelihoodScale N := by
  unfold scH
  have hN1 : (N : ℝ) = powScale 1000000 N := (prc_powScale_one N).symm
  rw [hN1, prc_powScale_pow4, prc_powScale_mul hN, prc_powScale_mul hN, likelihoodScale_eq]
  exact prc_powScale_mono hN (by norm_num)

/-- `Ω⁴ ≥ h⁵q²/(pε⁶)` for the function `Omega`, with `Ω = 1 + (h⁵q²/(pε⁶))^{1/4}`. -/
lemma prc_Omega_pow4 (ε h : ℝ) (N : ℕ) (hh : 0 ≤ h) :
    h ^ 5 * charge N ^ 2 / (likelihoodScale N * ε ^ 6) ≤ Omega ε h N ^ 4 := by
  have hX : 0 ≤ h ^ 5 * charge N ^ 2 / (likelihoodScale N * ε ^ 6) := by
    have h5 : 0 ≤ h ^ 5 := pow_nonneg hh 5
    have hq : 0 ≤ charge N ^ 2 := sq_nonneg _
    have hp : 0 ≤ likelihoodScale N * ε ^ 6 := by
      unfold likelihoodScale
      exact mul_nonneg (by positivity) (by positivity)
    exact div_nonneg (mul_nonneg h5 hq) hp
  set X := h ^ 5 * charge N ^ 2 / (likelihoodScale N * ε ^ 6) with hXdef
  have ht4 : (X ^ (1 / 4 : ℝ)) ^ 4 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  have ht0 : 0 ≤ X ^ (1 / 4 : ℝ) := Real.rpow_nonneg hX _
  unfold Omega
  rw [← hXdef]
  nlinarith [pow_nonneg ht0 2, pow_nonneg ht0 3]

/-- `dPlus ≤ h` at the inner scale. -/
lemma prc_dPlus_le_h {N : ℕ} (hN : 1 ≤ N) : dPlus (scH N) N ≤ scH N := by
  have hs : scH N = powScale (-260880) N := rfl
  rw [hs, prc_dPlus_powScale hN]
  unfold powScale
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hN
  · norm_num [eta]

/-- `ε ≤ h` at the inner scale, for `β ≥ 7/10`. -/
lemma prc_eps_le_h {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 7 / 10 ≤ β) :
    coreRadius β N ≤ scH N := by
  unfold coreRadius scH powScale
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hN
  · norm_num [eta]
    linarith

/-- `L = log(2N) ≥ 1` for `N ≥ 2`. -/
lemma prc_logScale_ge_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  unfold logScale RepulsiveChaos.logScale
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Real.exp 1 ≤ 2 * (N : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

/-- `2L² h ≤ 1/2` for large `N`: the exponent `-0.26088 + 2·0.001 < 0`. -/
lemma prc_L_sq_h_small : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 * logScale N ^ 2 * scH N ≤ 1 / 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 25888 / 100000 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 16000000 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; norm_num
  have hM0 : 0 < M := by rw [hM]; norm_num
  refine ⟨⌈M ^ (1 / c)⌉₊ + 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hn0 : 0 < (N : ℝ) := by linarith
  have hL1 : 1 ≤ logScale N := prc_logScale_ge_one hN2
  have hlog : logScale N = Real.log (2 * (N : ℝ)) := by
    unfold logScale RepulsiveChaos.logScale; rfl
  -- `L ≤ 2000 N^{1/1000}`
  have hLb : logScale N ≤ 2000 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
    have h := Real.log_le_rpow_div (x := 2 * (N : ℝ)) (ε := 1 / 1000) (by linarith) (by norm_num)
    have h2 : (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 1000 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hn0.le]
      have h22 : (2 : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact mul_le_mul_of_nonneg_right h22 (Real.rpow_nonneg hn0.le _)
    have h3 : (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) / (1 / 1000) = 1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
      ring
    rw [hlog]
    linarith
  -- `N^{2δ} h = N^{-c}`
  have hH : scH N = (N : ℝ) ^ (-(26088 / 100000 : ℝ)) := by
    unfold scH powScale eta
    congr 1
    norm_num
  have hpow2 : ((N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * scH N = (N : ℝ) ^ (-c) := by
    rw [hH, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1
    rw [hc]
    norm_num
  -- `N^{-c} ≤ 1/M`, since `N ≥ M^{1/c}`
  have hceil : ((⌈M ^ (1 / c)⌉₊ : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (show ⌈M ^ (1 / c)⌉₊ ≤ N by omega)
  have hMn : M ^ (1 / c) ≤ (N : ℝ) := (Nat.le_ceil _).trans hceil
  have hMc : M ≤ (N : ℝ) ^ c := by
    calc M = (M ^ (1 / c)) ^ c := by
          rw [← Real.rpow_mul hM0.le, one_div_mul_cancel hc0.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ c := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hMn hc0.le
  have hneg : (N : ℝ) ^ (-c) ≤ 1 / M := by
    rw [Real.rpow_neg hn0.le, ← one_div]
    exact one_div_le_one_div_of_le hM0 hMc
  -- assemble
  have hH0 : 0 ≤ scH N := by unfold scH powScale; positivity
  have hL0 : 0 ≤ logScale N := by linarith
  have hL2 : logScale N ^ 2 ≤ (2000 * (N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hL0 hLb 2
  have key1 : logScale N ^ 2 * scH N ≤ (2000 * (N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * scH N :=
    mul_le_mul_of_nonneg_right hL2 hH0
  have key2 : (2000 * (N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * scH N = 4000000 * (N : ℝ) ^ (-c) := by
    rw [← hpow2]; ring
  have hMval : (1 : ℝ) / M = 1 / 16000000 := by rw [hM]
  calc 2 * logScale N ^ 2 * scH N = 2 * (logScale N ^ 2 * scH N) := by ring
    _ ≤ 2 * ((2000 * (N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * scH N) := by linarith
    _ = 8000000 * (N : ℝ) ^ (-c) := by rw [key2]; ring
    _ ≤ 8000000 * (1 / M) := by linarith
    _ = 1 / 2 := by rw [hM]; norm_num

end ChaosF.Proofs
