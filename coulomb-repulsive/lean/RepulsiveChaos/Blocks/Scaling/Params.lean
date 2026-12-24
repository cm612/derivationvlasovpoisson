module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Blocks.Scaling.Force
public import RepulsiveChaos.Stress.Setting
public import RepulsiveChaos.Stress.Rest.ActionBound

@[expose] public section
namespace RepulsiveChaos

lemma rs_blockH_eq (N : ℕ) (hN : 0 < N) : blockH N = (N:ℝ)^(-1/6:ℝ) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  unfold blockH spacingD
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  norm_num

lemma rs_lambda_eq (δ : ℝ) (N : ℕ) (hN : 0 < N) :
    localLambda δ N = (N:ℝ)^(-1/6 - 49*δ/50) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  unfold localLambda
  rw [rs_scatterS_sq]
  unfold charge coreRadius bumpW
  rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx,
    ← Real.rpow_sub hx]
  congr 1
  push_cast
  ring

lemma rs_localTime_le (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ : 0 ≤ δ) :
    localTime δ N ≤ (N:ℝ)^(5/12:ℝ) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  have hx1 : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hb : localTime δ N = (N:ℝ)^(5/12 - 101/100*δ) := by
    unfold localTime
    rw [rs_blockH_eq N hN]
    unfold bumpW coreRadius
    rw [← Real.rpow_add hx, ← Real.rpow_sub hx]
    congr 1
    ring
  rw [hb]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

/-- (RS5) Parameters: with `k = blockBudget b = ⌈Cstar p⌉₊`, `lam = localLambda`, `T = t W/core`, `D = 5`: `StressParams.Valid` holds for `N ≥ N₀`:
`1 ≤ k` (`Cstar p > 0`), `k + T ≤ N⁵` (`T ≤ localTime = N^{5/12-1.01δ}`), `k lam ≤ N^{-δ}` (`k lam = Cstar N^{-1.105 δ}`...: `k lam ≈ Cstar N^{1/6-δ/8} N^{-1/6-0.98δ}`), `p.T ≤ N^{5/12}`. -/
theorem stress_params_valid (δ σ Cstar : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCs : 0 < Cstar) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (k : ℕ) (T B : ℝ), (k:ℝ) = ⌈Cstar*likelihoodScale δ N⌉₊ → 0 ≤ T → T ≤ localTime δ N → 0 ≤ B →
      ∀ p : StressParams, p.N = N → p.k = k → p.T = T → p.lam = localLambda δ N → fixedStressParams p 5 δ σ B →
        p.Valid ∧ p.T ≤ (N:ℝ)^(5/12:ℝ) := by
  set M : ℝ := max 128 (max (Cstar+1) ((2*Cstar)^(1/(21/200*δ)))) with hMdef
  have hM1 : (128:ℝ) ≤ M := le_max_left _ _
  have hM2 : Cstar + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : (2*Cstar)^(1/(21/200*δ)) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨⌈M⌉₊, ?_⟩
  intro N hN k T B hk hT0 hTloc hB0 p hpN hpk hpT hplam hfix
  obtain ⟨hD, hdel, hsig, hext⟩ := hfix
  have hMN : M ≤ (N:ℝ) := le_trans (Nat.le_ceil M) (by exact_mod_cast hN)
  have hx128 : (128:ℝ) ≤ N := le_trans hM1 hMN
  have hx : (0:ℝ) < N := by linarith
  have hx1 : (1:ℝ) ≤ N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hx
  have hkN : k = ⌈Cstar*likelihoodScale δ N⌉₊ := by exact_mod_cast hk
  have hLpos : 0 < Cstar * likelihoodScale δ N := mul_pos hCs (Real.rpow_pos_of_pos hx _)
  have hk_lt : (k:ℝ) < Cstar * (N:ℝ)^(1/6-δ/8) + 1 := by
    rw [hkN]
    have := Nat.ceil_lt_add_one hLpos.le
    unfold likelihoodScale at this
    exact this
  have hk1 : 1 ≤ k := by
    have := Nat.ceil_pos.mpr hLpos
    omega
  have hlam : localLambda δ N = (N:ℝ)^(-1/6 - 49*δ/50) := rs_lambda_eq δ N hNpos
  have hlam_pos : 0 < localLambda δ N := by
    rw [hlam]; exact Real.rpow_pos_of_pos hx _
  have hprod : (N:ℝ)^(1/6-δ/8) * (N:ℝ)^(-1/6 - 49*δ/50) = (N:ℝ)^(-(δ/8+49*δ/50)) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hsplit1 : (N:ℝ)^(-δ) = (N:ℝ)^(-(δ/8+49*δ/50)) * (N:ℝ)^(21/200*δ) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hsplit2 : (N:ℝ)^(-δ) = (N:ℝ)^(-1/6 - 49*δ/50) * (N:ℝ)^(1/6 - δ/50) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hdpos : 0 < 21/200*δ := mul_pos (by norm_num) hδ
  have hA : 2*Cstar ≤ (N:ℝ)^(21/200*δ) := by
    have h1 : ((2*Cstar)^(1/(21/200*δ)))^(21/200*δ) ≤ (N:ℝ)^(21/200*δ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (le_trans hM3 hMN) hdpos.le
    have h2 : ((2*Cstar)^(1/(21/200*δ)))^(21/200*δ) = 2*Cstar := by
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hdpos.ne', Real.rpow_one]
    linarith
  have hB' : 2 ≤ (N:ℝ)^(1/6-δ/50) := by
    have h7 : (N:ℝ)^(1/7:ℝ) ≤ (N:ℝ)^(1/6-δ/50) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h128 : (128:ℝ)^(1/7:ℝ) = 2 := by
      rw [show (128:ℝ) = (2:ℝ)^((7:ℕ):ℝ) by rw [Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h128le : (128:ℝ)^(1/7:ℝ) ≤ (N:ℝ)^(1/7:ℝ) :=
      Real.rpow_le_rpow (by norm_num) hx128 (by norm_num)
    linarith
  have hlamB : localLambda δ N ≤ (N:ℝ)^(-δ)/2 := by
    rw [hlam, hsplit2]
    have hpa : 0 < (N:ℝ)^(-1/6-49*δ/50) := Real.rpow_pos_of_pos hx _
    nlinarith [mul_nonneg hpa.le (sub_nonneg.mpr hB')]
  have hCB : Cstar * (N:ℝ)^(-(δ/8+49*δ/50)) ≤ (N:ℝ)^(-δ)/2 := by
    rw [hsplit1]
    have hpe : 0 < (N:ℝ)^(-(δ/8+49*δ/50)) := Real.rpow_pos_of_pos hx _
    nlinarith [mul_le_mul_of_nonneg_left hA hpe.le]
  have hklam : (k:ℝ) * localLambda δ N ≤ (N:ℝ)^(-δ) := by
    have h1 : (k:ℝ) * localLambda δ N ≤ (Cstar * (N:ℝ)^(1/6-δ/8) + 1) * localLambda δ N :=
      mul_le_mul_of_nonneg_right hk_lt.le hlam_pos.le
    have h2 : (Cstar * (N:ℝ)^(1/6-δ/8) + 1) * localLambda δ N
        = Cstar * (N:ℝ)^(-(δ/8+49*δ/50)) + localLambda δ N := by
      rw [hlam]
      linear_combination Cstar * hprod
    linarith [h1, h2, hCB, hlamB]
  have hTx : T ≤ (N:ℝ)^(5/12:ℝ) := le_trans hTloc (rs_localTime_le δ N hNpos (by linarith))
  have hN_1 : (N:ℝ)^(1/6-δ/8) ≤ (N:ℝ) := by
    calc (N:ℝ)^(1/6-δ/8) ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = N := Real.rpow_one _
  have hT_1 : (N:ℝ)^(5/12:ℝ) ≤ (N:ℝ) := by
    calc (N:ℝ)^(5/12:ℝ) ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = N := Real.rpow_one _
  have hsum : (k:ℝ) + T ≤ (N:ℝ)^(5:ℝ) := by
    have hCN : Cstar ≤ (N:ℝ) := by linarith
    have hk_le : (k:ℝ) < (N:ℝ)*(N:ℝ) + 1 := by
      have h3 : Cstar * (N:ℝ)^(1/6-δ/8) ≤ (N:ℝ)*(N:ℝ) :=
        mul_le_mul hCN hN_1 (Real.rpow_nonneg hx.le _) hx.le
      linarith
    have hT_le : T ≤ (N:ℝ) := le_trans hTx hT_1
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [mul_le_mul_of_nonneg_left hx128 (pow_nonneg hx.le 4),
      mul_le_mul_of_nonneg_left hx128 (pow_nonneg hx.le 3),
      mul_le_mul_of_nonneg_left hx128 (pow_nonneg hx.le 2)]
  have hN2 : 2 ≤ N := by
    have : (2:ℝ) ≤ N := by linarith
    exact_mod_cast this
  refine ⟨?_, by rw [hpT]; exact hTx⟩
  unfold StressParams.Valid
  refine ⟨by rw [hpN]; exact hN2, by rw [hpk]; exact hk1, by rw [hpT]; exact hT0,
    by rw [hD]; norm_num, by rw [hdel]; exact hδ, by rw [hsig]; exact hσ,
    by rw [hsig]; linarith, by rw [hplam]; exact hlam_pos, by rw [hext]; exact hB0,
    by rw [hpk, hpT, hpN, hD]; exact hsum, by rw [hpk, hpN, hdel, hplam]; exact hklam⟩

end RepulsiveChaos
