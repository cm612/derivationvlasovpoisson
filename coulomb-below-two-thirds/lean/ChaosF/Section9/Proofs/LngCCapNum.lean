module

public import ChaosF.Section3.Proofs.RfQB

/-! # Numerical conditions for the long-block capacity bound -/

@[expose] public section

namespace ChaosF.Proofs

open S3

theorem lngC_cap_num (Cv : ℝ) (hCv : 0 ≤ Cv) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ (D : Block N) (J U : ℝ),
    1 ≤ J → J ≤ sc (33/1000) N → BetaRange D.β → 1 ≤ D.k →
    D.k * (charge N / D.ε / sc eW N ^ 2) ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) →
    sc eW N ≤ U → (logScale N)^2 * sc eW N ≤ U / 16 → U ≤ (N:ℝ)^5 →
    ∀ B : rf_Box, B.U = U → B.w = sc eW N / J → J * (D.ε / sc eW N) ≤ B.a * max 1 B.U →
    rf_Num N ⟨D.ε, sc eW N, charge N / D.ε / sc eW N ^ 2, J, logScale N ^ (-(8:ℝ))⟩
      B J D.k Cv (Cv * (charge N / D.ε ^ 2))
      (Cv * (charge N / D.ε ^ 2) * ((N:ℝ) ^ (8/1000:ℝ) * (D.ε / sc eW N)))
      ((N:ℝ)^3) (rf_Kc N) := by
  obtain ⟨N₁, h₁⟩ := rf_logbig (1000 * Cv + 100)
  obtain ⟨N₂, h₂⟩ := rf_polylog (400 * Cv) (1 / 50) 0 (by norm_num)
  obtain ⟨N₃, h₃⟩ := rf_polylog 1 (1 / 100000) 8 (by norm_num)
  refine ⟨max (max N₁ N₂) N₃, fun N hN hN2 D J U hJ1 hJup hβ hk hsmall hWU hLW hU5 B hBU hBw hBa => ?_⟩
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx : (0 : ℝ) < N := by linarith
  have hx2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hLbig := h₁ N (by omega)
  have hL100 : 100 ≤ logScale N := by linarith
  have hL1 : 1 ≤ logScale N := by linarith
  set L := logScale N with hLdef
  change J ≤ (N : ℝ) ^ (33 / 1000 : ℝ) at hJup
  have hJ0 : 0 ≤ J := le_trans zero_le_one hJ1
  have hε : 0 < D.ε := block_eps_pos D hN2
  have hW : 0 < sc eW N := Real.rpow_pos_of_pos hx _
  have hcharge : 0 < charge N := by
    change 0 < (N : ℝ)⁻¹
    exact inv_pos.2 hx
  have hU : 0 < U := lt_of_lt_of_le hW hWU
  have hβ2 : D.β ≤ 739 / 1000 := hβ.2
  set W := sc eW N with hWdef
  set ε := D.ε with hεdef
  set q := charge N with hqdef
  have hεe : ε = (N : ℝ) ^ (-D.β) := rfl
  have hqe : q = (N : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
  have hWe : W = (N : ℝ) ^ eW := rfl
  have heW : eW = -(80276 / 1000000 : ℝ) := by unfold eW eta; norm_num
  have hlam : 0 < q / ε / W ^ 2 := div_pos (div_pos hcharge hε) (pow_pos hW 2)
  have hη : 0 < L ^ (-(8 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hηe : L ^ (-(8 : ℝ)) = (L ^ 8)⁻¹ := by
    rw [Real.rpow_neg (by linarith)]; norm_num
  have hL8 : L ≤ L ^ 8 := le_self_pow₀ hL1 (by norm_num)
  have hL80 : 0 < L ^ 8 := pow_pos (by linarith) 8
  have hrp : ∀ y z : ℝ, y ≤ z → (N : ℝ) ^ y ≤ (N : ℝ) ^ z :=
    fun y z h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have h8N : L ^ 8 ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := by
    have := h₃ N (by omega)
    rwa [one_mul] at this
  have hJ2sq : J ^ 2 ≤ (N : ℝ) ^ (66 / 1000 : ℝ) := by
    refine (pow_le_pow_left₀ hJ0 hJup 2).trans (le_of_eq ?_)
    rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hJN : J ≤ (N : ℝ) := by
    refine hJup.trans ((hrp _ 1 (by norm_num)).trans (le_of_eq (Real.rpow_one _)))
  have hlam_eq : q / ε / W ^ 2 = (N : ℝ) ^ (-1 + D.β - 2 * eW) := by
    rw [hqe, hεe, hWe, ← Real.rpow_natCast ((N : ℝ) ^ eW) 2, ← Real.rpow_mul hx.le,
      ← Real.rpow_sub hx, ← Real.rpow_sub hx]
    congr 1; push_cast; ring
  have hlamJ : q / ε / W ^ 2 * J ^ 2 ≤ (N : ℝ) ^ (-(3 / 100 : ℝ)) := by
    rw [hlam_eq]
    refine (mul_le_mul_of_nonneg_left hJ2sq (Real.rpow_nonneg hx.le _)).trans ?_
    rw [← Real.rpow_add hx]
    exact hrp _ _ (by rw [heW]; linarith)
  have hbig : (N : ℝ) ^ 13 ≤ 2 ^ rf_Kc N := rf_Kc_pow hN2
  have hNpow : ∀ n : ℕ, n ≤ 13 → (N : ℝ) ^ n ≤ 2 ^ rf_Kc N :=
    fun n hn => (pow_le_pow_right₀ hx1 hn).trans hbig
  have hWinv : 1 / W ≤ (N : ℝ) := by
    have e : 1 / W = (N : ℝ) ^ (-eW) := by rw [hWe, Real.rpow_neg hx.le, one_div]
    rw [e]
    exact (hrp _ 1 (by rw [heW]; norm_num)).trans (le_of_eq (Real.rpow_one _))
  have hεinv : 1 / ε ≤ (N : ℝ) := by
    have e : 1 / ε = (N : ℝ) ^ D.β := by rw [hεe, Real.rpow_neg hx.le, one_div, inv_inv]
    rw [e]
    exact (hrp _ 1 (by linarith)).trans (le_of_eq (Real.rpow_one _))
  have hcomm : ∀ c : ℝ, 0 ≤ c → ∀ d : ℝ, 0 < d → 1 / d ≤ (N : ℝ) → c / d ≤ c * N := by
    intro c hc d _ h
    have e : c / d = c * (1 / d) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h hc
  have h2N3 : 2 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by
    rw [pow_succ' (N : ℝ) 3]
    exact mul_le_mul_of_nonneg_right hx2 (by positivity)
  refine
    { logN := hL100
      par := ⟨hε, hW, hlam, hJ1, hη, ?_⟩
      eta_eq := rfl
      C1_nn := hCv
      C1_small := ?_
      Ea_nn := ?_
      ev_nn := mul_nonneg (mul_nonneg hCv (div_nonneg hcharge.le (sq_nonneg _)))
        (mul_nonneg (Real.rpow_nonneg hx.le _) (div_nonneg hε.le hW.le))
      ext_small := ?_
      one_le_k := hk
      lam_k := ?_
      lam_J := ?_
      one_le_J0 := hJ1
      J0_le := le_rfl
      w_eq := hBw
      W_le_U := by rw [hBU]; exact hWU
      Lw := ?_
      slabs := hBa
      logR := ?_
      tail := ?_
      Xm_nn := by positivity
      K_v := ?_
      K_J := hJN.trans (le_of_eq_of_le (pow_one _).symm (hNpow 1 (by norm_num)))
      K_R := ?_ }
  · change L ^ (-(8 : ℝ)) ≤ 1
    rw [hηe]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  · change 1000 * (Cv * L ^ (-(8 : ℝ))) ≤ 1
    have e : 1000 * (Cv * L ^ (-(8 : ℝ))) = 1000 * Cv / L ^ 8 := by rw [hηe]; ring
    rw [e, div_le_one hL80]
    linarith
  · exact mul_nonneg hCv (div_nonneg hcharge.le (sq_nonneg _))
  · set Y := (N : ℝ) ^ (8 / 1000 : ℝ)
    change (Cv * (q / ε ^ 2) * J * (ε / W) + Cv * (q / ε ^ 2) * (Y * (ε / W))) * J ≤ W / 200
    have he : (Cv * (q / ε ^ 2) * J * (ε / W) + Cv * (q / ε ^ 2) * (Y * (ε / W))) * J =
        Cv * ((q / ε / W ^ 2 * J ^ 2) + (q / ε / W ^ 2 * (Y * J))) * W := by
      field_simp [hε.ne', hW.ne']
      <;> ring
    rw [he]
    have hyj : Y * J ≤ (N : ℝ) ^ (41 / 1000 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hJup (Real.rpow_nonneg hx.le _)).trans ?_
      rw [← Real.rpow_add hx]
      exact hrp _ _ (by norm_num)
    have hgain : q / ε / W ^ 2 * (Y * J) ≤ (N : ℝ) ^ (-(3 / 100 : ℝ)) := by
      rw [hlam_eq]
      refine (mul_le_mul_of_nonneg_left hyj (Real.rpow_nonneg hx.le _)).trans ?_
      rw [← Real.rpow_add hx]
      exact hrp _ _ (by rw [heW]; linarith)
    have hCvN : 400 * Cv ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
      simpa only [pow_zero, mul_one] using h₂ N (by omega)
    have haux := mul_le_mul_of_nonneg_right hCvN
      (Real.rpow_nonneg hx.le (-(3 / 100 : ℝ)))
    rw [← Real.rpow_add hx] at haux
    have hpow : (N : ℝ) ^ (1 / 50 + -(3 / 100) : ℝ) ≤ 1 := by
      simpa only [Real.rpow_zero] using hrp (1 / 50 + -(3 / 100)) 0 (by norm_num)
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hlamJ hgain) hCv
    apply (mul_le_mul_of_nonneg_right hsum hW.le).trans
    have hz := haux.trans hpow
    have hs : Cv * ((N : ℝ) ^ (-(3 / 100 : ℝ)) + (N : ℝ) ^ (-(3 / 100 : ℝ))) ≤ 1 / 200 := by
      linarith only [hz]
    calc
      _ ≤ (1 / 200) * W := mul_le_mul_of_nonneg_right hs hW.le
      _ = W / 200 := by ring
  · change q / ε / W ^ 2 * D.k ≤ L ^ (-(8 : ℝ))
    rw [mul_comm, hηe]
    refine hsmall.trans ?_
    rw [Real.rpow_neg hx.le]
    exact inv_anti₀ hL80 h8N
  · change q / ε / W ^ 2 * J ^ 2 ≤ L ^ (-(8 : ℝ))
    refine hlamJ.trans ?_
    rw [hηe, Real.rpow_neg hx.le]
    exact inv_anti₀ hL80 (h8N.trans (hrp _ _ (by norm_num)))
  · change L ^ 2 * (W / J) ≤ B.U / 16
    rw [hBU]
    exact (mul_le_mul_of_nonneg_left (div_le_self hW.le hJ1) (sq_nonneg _)).trans hLW
  · change Real.log (2 + 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3) / ε) ≤ 100 * L
    have h36 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
    have h1 : 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3) / ε ≤ 4 * (N : ℝ) ^ 7 := by
      refine (hcomm _ (by positivity) ε hε hεinv).trans ?_
      have e : 4 * (N : ℝ) ^ 7 = 4 * (N : ℝ) ^ 6 * N := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) hx.le
    have h2 : 2 + 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3) / ε ≤ (N : ℝ) ^ 10 := by
      have h8 : (8 : ℝ) ≤ (N : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx2 3
        norm_num at this; linarith
      have h7 : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hx1
      have e : (N : ℝ) ^ 10 = (N : ℝ) ^ 3 * (N : ℝ) ^ 7 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right h8 (le_trans zero_le_one h7)
      linarith
    have hpos : 0 < 2 + 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3) / ε := by
      have := div_nonneg (by positivity : (0:ℝ) ≤ 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3)) hε.le
      linarith
    have h4 := Real.log_le_log hpos h2
    rw [Real.log_pow] at h4
    have h5 : Real.log (N : ℝ) ≤ L := Real.log_le_log hx (by linarith : (N : ℝ) ≤ 2 * N)
    push_cast at h4
    linarith
  · change B.U * J / W * Real.exp (-(L) ^ 2 / 4) ≤ 1
    rw [hBU]
    have hexp : Real.exp (-(L) ^ 2 / 4) ≤ ((N : ℝ) ^ 8)⁻¹ := by
      have h5 : Real.log (N : ℝ) ≤ L := Real.log_le_log hx (by linarith : (N : ℝ) ≤ 2 * N)
      have h8 : (8 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 8) := by rw [Real.log_pow]; norm_num
      have e : ((N : ℝ) ^ 8)⁻¹ = Real.exp (-(8 * Real.log N)) := by
        rw [Real.exp_neg, h8, Real.exp_log (pow_pos hx 8)]
      rw [e]
      refine Real.exp_le_exp.2 ?_
      have h64 : 32 * L ≤ L ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have h1 : U * J / W ≤ (N : ℝ) ^ 7 := by
      refine (hcomm _ (mul_nonneg hU.le hJ0) W hW hWinv).trans ?_
      have e : (N : ℝ) ^ 7 = (N : ℝ) ^ 5 * N * N := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hU5 hJN hJ0 (by positivity)) hx.le
    refine (mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)).trans ?_
    have e : (N : ℝ) ^ 7 * ((N : ℝ) ^ 8)⁻¹ = (N : ℝ)⁻¹ := by field_simp
    rw [e]
    exact inv_le_one_of_one_le₀ hx1
  · change 2 * (N : ℝ) ^ 3 / W ≤ 2 ^ rf_Kc N
    refine (hcomm _ (by positivity) W hW hWinv).trans ?_
    refine (mul_le_mul_of_nonneg_right h2N3 hx.le).trans ?_
    rw [← pow_succ]
    exact hNpow 5 (by norm_num)
  · change 1 + 2 * (N : ℝ) ^ 3 / ε ≤ 2 ^ rf_Kc N
    have h1 : 2 * (N : ℝ) ^ 3 / ε ≤ (N : ℝ) ^ 5 := by
      refine (hcomm _ (by positivity) ε hε hεinv).trans ?_
      refine (mul_le_mul_of_nonneg_right h2N3 hx.le).trans (le_of_eq ?_)
      ring
    have h2 : 1 + (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 := by
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hx1
      have e : (N : ℝ) ^ 6 = N * (N : ℝ) ^ 5 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right hx2 (le_trans zero_le_one h3)
      linarith
    exact (add_le_add le_rfl h1).trans (h2.trans (hNpow 6 (by norm_num)))

end ChaosF.Proofs
