module
public import ChaosF.Section4.Proofs.TrpMeanFinA
public import ChaosF.Section4.Proofs.TrpMeanTop
public import ChaosF.Section4.Proofs.TrpPassB

/-! # `trp_mean_stmt`: the powers of `N` in the kernel bounds (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter Topology

theorem trp_X_pow {N : ℕ} : (N : ℝ) = trpPw N 1000000 := trpPw_million.symm

theorem trp_q_pow {N : ℕ} (hN : 2 ≤ N) : |charge N| = trpPw N (-1000000) := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : charge N = (N : ℝ) ^ (-(1 : ℝ)) := by
    unfold charge; rw [Real.rpow_neg_one]
  have e : trpPw N (-1000000) = (N : ℝ) ^ (-(1 : ℝ)) := by
    unfold trpPw; congr 1; norm_num [eta]
  rw [e, hq, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]

theorem trp_d_pow {N : ℕ} (hN : 2 ≤ N) : Step.dFlat N = trpPw N (-378559) := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold trpPw
  rw [trp_dflat_eq (by omega)]
  congr 1; ring

theorem trp_h_pow {N : ℕ} {h : ℝ} (hh : h = scH N) : h = trpPw N (-260880) := by
  rw [hh, trp_scH_eq]; unfold trpPw; congr 1; ring

theorem trp_p_pow {N : ℕ} : likelihoodScale N = trpPw N 100315 := by
  unfold trpPw; rw [trp_LS_eq]

theorem trp_eps_pow {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 2 ≤ N) :
    (E.ε N) ^ (-(1 / 10000 : ℝ)) ≤ trpPw N 74 := by
  have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hε : E.ε N = (N : ℝ) ^ (-E.β) := rfl
  rw [hε, ← Real.rpow_mul hx0.le]
  unfold trpPw
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have h2 := hβ.2
  show -E.β * (-(1 / 10000 : ℝ)) ≤ 74 * eta
  unfold eta
  linarith

/-- `N h³ q² ε^{-δ} / d² ≤ N^{-1025448 η}` up to the constant. -/
theorem trp_B_num {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 2 ≤ N) {h : ℝ}
    (hh : h = trpPw N (-260880)) (CB : ℝ) (hCB : 0 ≤ CB) :
    CB * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) / (Step.dFlat N) ^ 2
      ≤ CB * trpPw N (-1025448) := by
  have hpc : (N : ℝ) * h ^ 3 * |charge N| ^ 2 / (Step.dFlat N) ^ 2 = trpPw N (-1025522) := by
    rw [hh, trp_q_pow hN, trp_d_pow hN, trp_X_pow (N := N), div_eq_mul_inv,
      trpPw_pow hN 2 (-378559), ← trpPw_neg hN, trpPw_pow hN 3 (-260880), trpPw_pow hN 2 (-1000000)]
    simp only [trpPw_mul hN]
    congr 1; norm_num
  have hpos : 0 ≤ CB * trpPw N (-1025522) := mul_nonneg hCB (trpPw_pos hN _).le
  calc CB * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) / (Step.dFlat N) ^ 2
      = CB * ((N : ℝ) * h ^ 3 * |charge N| ^ 2 / (Step.dFlat N) ^ 2) * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
        ring
    _ = CB * trpPw N (-1025522) * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by rw [hpc]
    _ ≤ CB * trpPw N (-1025522) * trpPw N 74 := mul_le_mul_of_nonneg_left (trp_eps_pow hβ hN) hpos
    _ = CB * trpPw N (-1025448) := by rw [mul_assoc, trpPw_mul hN]; norm_num

/-- The column and row means: `N h³ q² ε^{-δ} ≤ N^{-1782566 η}` up to the constant. -/
theorem trp_M_num {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 2 ≤ N) {h : ℝ}
    (hh : h = trpPw N (-260880)) (CM : ℝ) (hCM : 0 ≤ CM) :
    CM * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))
      ≤ CM * trpPw N (-1782566) := by
  have hpc : (N : ℝ) * h ^ 3 * |charge N| ^ 2 = trpPw N (-1782640) := by
    rw [hh, trp_q_pow hN, trp_X_pow (N := N), trpPw_pow hN 3 (-260880), trpPw_pow hN 2 (-1000000)]
    simp only [trpPw_mul hN]
    congr 1; norm_num
  have hpos : 0 ≤ CM * trpPw N (-1782640) := mul_nonneg hCM (trpPw_pos hN _).le
  calc CM * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))
      = CM * ((N : ℝ) * h ^ 3 * |charge N| ^ 2) * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by ring
    _ = CM * trpPw N (-1782640) * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by rw [hpc]
    _ ≤ CM * trpPw N (-1782640) * trpPw N 74 := mul_le_mul_of_nonneg_left (trp_eps_pow hβ hN) hpos
    _ = CM * trpPw N (-1782566) := by rw [mul_assoc, trpPw_mul hN]; norm_num

/-- The mean bias: `N h³ q² ε^{-δ} (d♭ + |q|) ≤ 2 N^{-2161125 η}` up to the constant. -/
theorem trp_beta_num {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 2 ≤ N) {h : ℝ}
    (hh : h = trpPw N (-260880)) (Cβ : ℝ) (hCβ : 0 ≤ Cβ) :
    Cβ * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (Step.dFlat N + |charge N|)
      ≤ 2 * Cβ * trpPw N (-2161125) := by
  have hdq : Step.dFlat N + |charge N| ≤ 2 * trpPw N (-378559) := by
    rw [trp_q_pow hN, trp_d_pow hN]
    have : trpPw N (-1000000) ≤ trpPw N (-378559) := trpPw_le hN (by norm_num)
    linarith
  have hM' : Cβ * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))
      ≤ Cβ * trpPw N (-1782566) := trp_M_num hβ hN hh Cβ hCβ
  have hd0 : 0 ≤ trpPw N (-378559) := (trpPw_pos hN _).le
  have hpos : 0 ≤ Cβ * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
    have hX : (0 : ℝ) ≤ N := by positivity
    have hh0 : 0 ≤ h := by rw [hh]; exact (trpPw_pos hN _).le
    have hεp : 0 ≤ (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
      have hx0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      exact Real.rpow_nonneg (by
        show 0 ≤ (N : ℝ) ^ (-E.β)
        exact (Real.rpow_pos_of_pos hx0 _).le) _
    positivity
  calc Cβ * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (Step.dFlat N + |charge N|)
      ≤ Cβ * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (2 * trpPw N (-378559)) :=
        mul_le_mul_of_nonneg_left hdq hpos
    _ = 2 * (Cβ * (N : ℝ) * h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) * trpPw N (-378559) := by ring
    _ ≤ 2 * (Cβ * trpPw N (-1782566)) * trpPw N (-378559) := by
        apply mul_le_mul_of_nonneg_right _ hd0
        linarith [hM']
    _ = 2 * Cβ * trpPw N (-2161125) := by
        rw [show (-2161125 : ℝ) = -1782566 + -378559 by norm_num, ← trpPw_mul hN]; ring

end ChaosF.Proofs
