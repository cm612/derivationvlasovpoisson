module

public import ChaosF.Section4.Proofs.PrcCell
public import ChaosF.Section4.Proofs.PrcInner

/-! # Part F, Section 4: scale facts for the near prices (`S:prices`)

The three pairs of scales `(h, d)` of `Step.Scales` (`scH, scd`; `sch1, scd1`; `N^{-233783η}, scd1`)
satisfy the elementary inequalities of the cells: `scH ≤ h ≤ sch1`, `d ≤ h`, `d ≤ d₊ ≤ h`
with `d₊ = dPlus h N`, `√(N h) d₊ = 1`, `N h³ d₊ = h √(N h³)`, and `2L² h ≤ 1/2` for large `N`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

lemma prc_powScale_pow3 (j : ℤ) (N : ℕ) : powScale j N ^ 3 = powScale (3 * j) N := by
  unfold powScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  push_cast
  ring

/-- `2L² sch1 ≤ 1/2` for large `N` (the copy of `prc_L_sq_h_small` with the larger scale). -/
lemma prc_L_sq_sch1_small : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 * logScale N ^ 2 * sch1 N ≤ 1 / 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 217583 / 1000000 := ⟨_, rfl⟩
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
  have hH : sch1 N = (N : ℝ) ^ (-(219583 / 1000000 : ℝ)) := by
    unfold sch1 powScale eta
    congr 1
    norm_num
  have hpow2 : ((N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * sch1 N = (N : ℝ) ^ (-c) := by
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
  have hH0 : 0 ≤ sch1 N := by unfold sch1 powScale; positivity
  have hL0 : 0 ≤ logScale N := by linarith
  have hL2 : logScale N ^ 2 ≤ (2000 * (N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hL0 hLb 2
  have key1 : logScale N ^ 2 * sch1 N ≤ (2000 * (N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * sch1 N :=
    mul_le_mul_of_nonneg_right hL2 hH0
  have key2 : (2000 * (N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * sch1 N = 4000000 * (N : ℝ) ^ (-c) := by
    rw [← hpow2]; ring
  have hMval : (1 : ℝ) / M = 1 / 16000000 := by rw [hM]
  calc 2 * logScale N ^ 2 * sch1 N = 2 * (logScale N ^ 2 * sch1 N) := by ring
    _ ≤ 2 * ((2000 * (N : ℝ) ^ (1 / 1000 : ℝ)) ^ 2 * sch1 N) := by linarith
    _ = 8000000 * (N : ℝ) ^ (-c) := by rw [key2]; ring
    _ ≤ 8000000 * (1 / M) := by linarith
    _ = 1 / 2 := by rw [hM]; norm_num

/-- `d₊ ≤ N^{jη}` type bound: `N^{kη} ≤ d₊` at the scale `N^{jη}`, when `kη ≤ -(1+jη)/2`. -/
lemma prc_dPlus_powScale_ge {N : ℕ} (hN : 1 ≤ N) {j k : ℤ}
    (hjk : (k : ℝ) * eta ≤ -(1 + (j : ℝ) * eta) / 2) :
    powScale k N ≤ dPlus (powScale j N) N := by
  rw [prc_dPlus_powScale hN]
  unfold powScale
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hN
  · exact hjk

/-- `d₊ ≤ N^{jη}` for `jη ≥ -1/3`. -/
lemma prc_dPlus_powScale_le {N : ℕ} (hN : 1 ≤ N) {j : ℤ} (hj : (-333333 : ℝ) ≤ (j : ℝ)) :
    dPlus (powScale j N) N ≤ powScale j N := by
  rw [prc_dPlus_powScale hN]
  unfold powScale
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hN
  · simp only [eta]
    linarith

/-- `√(N h) d₊ = 1`. -/
lemma prc_sqrt_mul_dPlus {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) :
    Real.sqrt (N * h) * dPlus h N = 1 := by
  have hx : 0 < (N : ℝ) * h := mul_pos (prc_N_pos hN) hh
  unfold dPlus
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
  norm_num

lemma prc_dPlus_pos {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) : 0 < dPlus h N := by
  have hx : 0 < (N : ℝ) * h := mul_pos (prc_N_pos hN) hh
  unfold dPlus
  exact Real.rpow_pos_of_pos hx _

/-- `N h³ d₊ = h √(N h³)`. -/
lemma prc_nh3_dPlus {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) :
    (N : ℝ) * h ^ 3 * dPlus h N = h * Real.sqrt (N * h ^ 3) := by
  have hx : 0 < (N : ℝ) * h := mul_pos (prc_N_pos hN) hh
  have hb : 0 < Real.sqrt (N * h) := Real.sqrt_pos.2 hx
  have hb2 : Real.sqrt (N * h) ^ 2 = N * h := Real.sq_sqrt hx.le
  have hd : dPlus h N = (Real.sqrt (N * h))⁻¹ := by
    unfold dPlus
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.le]
  have hs : Real.sqrt (N * h ^ 3) = h * Real.sqrt (N * h) := by
    rw [show (N : ℝ) * h ^ 3 = h ^ 2 * (N * h) by ring, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
  have e : (N : ℝ) * h ^ 3 = h * (h * Real.sqrt (N * h)) * Real.sqrt (N * h) := by
    linear_combination (-h ^ 2) * hb2
  rw [hd, hs, e]
  field_simp

/-- The scale facts of the three pairs `(h, d)`: `0 < d`, `0 < h`, `scH ≤ h ≤ sch1`, `d ≤ h`,
`d₊ ≤ h`, `d ≤ d₊`, `√(N h) d₊ = 1`. -/
lemma prc_sc_facts {N : ℕ} (hN : 2 ≤ N) {h d : ℝ}
    (hsc : (h = scH N ∧ d = scd N) ∨ (h = sch1 N ∧ d = scd1 N) ∨
      (h = powScale (-233783) N ∧ d = scd1 N)) :
    0 < d ∧ 0 < h ∧ scH N ≤ h ∧ h ≤ sch1 N ∧ d ≤ h ∧ dPlus h N ≤ h ∧ d ≤ dPlus h N ∧
      Real.sqrt (N * h) * dPlus h N = 1 := by
  have hN1 : 1 ≤ N := by omega
  rcases hsc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hh : 0 < scH N := prc_powScale_pos _ hN1
    refine ⟨prc_powScale_pos _ hN1, hh, le_rfl, prc_scH_le_sch1 hN1, ?_, ?_, prc_scd_le_dPlus_scH hN1,
      prc_sqrt_mul_dPlus hN1 hh⟩
    · exact prc_powScale_mono hN1 (by norm_num : (-370559 : ℤ) ≤ -260880)
    · exact prc_dPlus_powScale_le hN1 (j := -260880) (by norm_num)
  · have hh : 0 < sch1 N := prc_powScale_pos _ hN1
    refine ⟨prc_powScale_pos _ hN1, hh, prc_scH_le_sch1 hN1, le_rfl, ?_, ?_, ?_,
      prc_sqrt_mul_dPlus hN1 hh⟩
    · exact prc_powScale_mono hN1 (by norm_num : (-390269 : ℤ) ≤ -219583)
    · exact prc_dPlus_powScale_le hN1 (j := -219583) (by norm_num)
    · exact prc_dPlus_powScale_ge hN1 (j := -219583) (k := -390269) (by norm_num [eta])
  · have hh : 0 < powScale (-233783) N := prc_powScale_pos _ hN1
    refine ⟨prc_powScale_pos _ hN1, hh, prc_scH_le_scHm hN1,
      prc_powScale_mono hN1 (by norm_num : (-233783 : ℤ) ≤ -219583), ?_, ?_, ?_,
      prc_sqrt_mul_dPlus hN1 hh⟩
    · exact prc_powScale_mono hN1 (by norm_num : (-390269 : ℤ) ≤ -233783)
    · exact prc_dPlus_powScale_le hN1 (j := -233783) (by norm_num)
    · exact prc_dPlus_powScale_ge hN1 (j := -233783) (k := -390269) (by norm_num [eta])

/-- The elementary cell hypotheses of `PrcCellScales` on the three pairs of scales. -/
lemma prc_cell_scales_of {N : ℕ} {E : Env} {I : Step N} (hN : 2 ≤ N)
    (hsmall : 2 * logScale N ^ 2 * sch1 N ≤ 1 / 2) (hβ : E.β ≤ 1) (hI : I.Scales) (hab : I.a ≤ I.b) :
    PrcCellScales E I := by
  obtain ⟨-, hh, -, hhs, -⟩ := prc_sc_facts hN (h := I.h) (d := I.d) hI
  have hL : 0 ≤ 2 * logScale N ^ 2 := by
    have := prc_logScale_ge_one hN
    positivity
  exact
    { two_le := hN
      h_pos := hh
      h_small := (mul_le_mul_of_nonneg_left hhs hL).trans hsmall
      eps_lower := prc_eps_lower hN E hβ
      order := hab }

/-- `N h³ scH T ≤ p` for `0 ≤ h ≤ sch1`, with `T = N^{18000η}`. -/
lemma prc_pT_bound {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 ≤ h) (hhs : h ≤ sch1 N) :
    (N : ℝ) * h ^ 3 * scH N * powScale 18000 N ≤ likelihoodScale N := by
  have h3 : h ^ 3 ≤ sch1 N ^ 3 := pow_le_pow_left₀ hh hhs 3
  have hnn : 0 ≤ (N : ℝ) * scH N * powScale 18000 N :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (prc_powScale_pos _ hN).le) (prc_powScale_pos _ hN).le
  have e : (N : ℝ) * sch1 N ^ 3 * scH N * powScale 18000 N = powScale 98371 N := by
    unfold sch1 scH
    rw [prc_powScale_pow3, show (N : ℝ) = powScale 1000000 N from (prc_powScale_one N).symm,
      prc_powScale_mul hN, prc_powScale_mul hN, prc_powScale_mul hN]
    congr 1
  calc (N : ℝ) * h ^ 3 * scH N * powScale 18000 N
      = (N : ℝ) * scH N * powScale 18000 N * h ^ 3 := by ring
    _ ≤ (N : ℝ) * scH N * powScale 18000 N * sch1 N ^ 3 := mul_le_mul_of_nonneg_left h3 hnn
    _ = powScale 98371 N := by rw [← e]; ring
    _ ≤ powScale 100315 N := prc_powScale_mono hN (by norm_num)
    _ = likelihoodScale N := (likelihoodScale_eq N).symm

/-- `h ≤ s²` with `s = N^{-9000η}`, for `h ≤ sch1`. -/
lemma prc_h_le_s2 {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hhs : h ≤ sch1 N) :
    h ≤ powScale (-9000) N * powScale (-9000) N := by
  rw [prc_powScale_mul hN]
  exact hhs.trans (prc_powScale_mono (j := -219583) (j' := -9000 + -9000) hN (by norm_num))

/-- `s² T = 1` with `s = N^{-9000η}`, `T = N^{18000η}`. -/
lemma prc_sT {N : ℕ} (hN : 1 ≤ N) :
    powScale (-9000) N * powScale (-9000) N * powScale 18000 N = 1 := by
  rw [prc_powScale_mul hN, prc_powScale_mul hN]
  norm_num [prc_powScale_zero]

end ChaosF.Proofs
