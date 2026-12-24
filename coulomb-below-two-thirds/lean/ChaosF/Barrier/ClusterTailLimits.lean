module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.ClusterTailScales

/-! # Section 13, B5 (cluster tail): the limits of the scales, eventually in `N`.

Each lemma is one limit or one eventual inequality needed by `cluster_dynamics` (step 1 of the route).
`ct_rpow_inv_sq`, `ct_rpow_mul`: the exponent identities used for `Rh = N^{-1/3}`.  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology

/-- `(N^{-1/3})² = N^{-2/3}`. -/
theorem ct_rpow_sq (N : ℝ) (hN : 0 < N) :
    ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  norm_num

/-- `N⁻¹ · N^{2/3} = N^{-1/3}`. -/
theorem ct_rpow_mul (N : ℝ) (hN : 0 < N) :
    N⁻¹ * N ^ (2 / 3 : ℝ) = N ^ (-(1 / 3 : ℝ)) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hN]
  norm_num

/-- The speed scale tends to infinity. -/
theorem ct_Smu_atTop {μ ε : ℕ → ℝ} (hspeed : Tendsto (fun N : ℕ => μ N / (N * ε N)) atTop atTop) :
    Tendsto (fun N : ℕ => Real.sqrt (μ N / (N * ε N))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp hspeed

/-- `ε/S_μ → 0`, from the drift limit (`log²N ≥ R` eventually). -/
theorem ct_eps_over_Smu {R μ ε : ℕ → ℝ}
    (hdrift : Tendsto (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N)) * Real.log N ^ 2 / R N) atTop (𝓝 0))
    (hR : ∀ N : ℕ, 1 ≤ N → 0 < R N) (hRle : ∀ N : ℕ, 1 ≤ N → R N ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (hε : ∀ N : ℕ, 1 ≤ N → 0 < ε N) :
    Tendsto (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N))) atTop (𝓝 0) := by
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdrift ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact div_nonneg (hε N hN).le (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1, hlog] with N hN hL
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hR1 : R N ≤ 1 := (hRle N hN).trans (Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num))
    have hsq : 1 ≤ Real.log N ^ 2 := by nlinarith
    have h1 : 1 ≤ Real.log N ^ 2 / R N := (one_le_div (hR N hN)).2 (by linarith)
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right (div_nonneg (hε N hN).le (Real.sqrt_nonneg _)) h1

/-- `τ → 0`. -/
theorem ct_tau_tendsto (c₀ B : ℝ) (μ ε : ℕ → ℝ) (hc₀ : 0 ≤ c₀) (hB : 1 ≤ B)
    (hε : ∀ N : ℕ, 1 ≤ N → 0 < ε N) (hμ : ∀ N : ℕ, 1 ≤ N → 1 ≤ μ N)
    (hepsS : Tendsto (fun N : ℕ => ε N / Real.sqrt (μ N / (N * ε N))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => clusterTime c₀ B μ ε N) atTop (𝓝 0) := by
  have hup : Tendsto (fun N : ℕ => c₀ * (ε N / Real.sqrt (μ N / (N * ε N)))) atTop (𝓝 0) := by
    simpa using hepsS.const_mul c₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    unfold clusterTime
    exact div_nonneg (mul_nonneg hc₀ (hε N hN).le) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact ct_clusterTime_le c₀ B μ ε N hc₀ hB hN (hε N hN) (hμ N hN)

/-- The far acceleration term: `τ²·(Q/R²) ≤ κR/2`, from `E²Q/R³ → 0` (`E = ε/S_μ`, `Q = N^{-2/3}`). -/
theorem ct_far_ev (c₀ κ : ℝ) (hc₀ : 0 < c₀) (hκ : 0 < κ) (τ R Q E : ℕ → ℝ)
    (hτ : ∀ᶠ N in atTop, 0 ≤ τ N ∧ τ N ≤ c₀ * E N) (hR : ∀ᶠ N in atTop, 0 < R N)
    (hQ : ∀ᶠ N in atTop, 0 ≤ Q N)
    (hacc : Tendsto (fun N => E N ^ 2 * Q N / R N ^ 3) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, τ N ^ 2 * (Q N / R N ^ 2) ≤ κ * R N / 2 := by
  have hlt : (0 : ℝ) < κ / (2 * c₀ ^ 2) := by positivity
  filter_upwards [hτ, hR, hQ, hacc.eventually (gt_mem_nhds hlt)] with N hτN hRN hQN hX
  obtain ⟨h0, h1⟩ := hτN
  have hEN : 0 ≤ E N := by nlinarith
  have hXN : 0 ≤ E N ^ 2 * Q N / R N ^ 3 := by positivity
  have hτ2 : τ N ^ 2 ≤ (c₀ * E N) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hQR : 0 ≤ Q N / R N ^ 2 := by positivity
  have key : (c₀ * E N) ^ 2 * (Q N / R N ^ 2) = c₀ ^ 2 * (E N ^ 2 * Q N / R N ^ 3) * R N := by
    field_simp
  have hc2 : c₀ ^ 2 * (E N ^ 2 * Q N / R N ^ 3) < κ / 2 := by
    have h2c : 0 < 2 * c₀ ^ 2 := by positivity
    have : (E N ^ 2 * Q N / R N ^ 3) < κ / (2 * c₀ ^ 2) := hX
    rw [lt_div_iff₀ h2c] at this
    nlinarith
  have hmul : τ N ^ 2 * (Q N / R N ^ 2) ≤ (c₀ * E N) ^ 2 * (Q N / R N ^ 2) :=
    mul_le_mul_of_nonneg_right hτ2 hQR
  have hfin : c₀ ^ 2 * (E N ^ 2 * Q N / R N ^ 3) * R N ≤ κ / 2 * R N :=
    mul_le_mul_of_nonneg_right hc2.le hRN.le
  linarith

/-- The near acceleration term: `τ²·(2k/N)/Rh² ≤ κR/2` with `Rh = N^{-1/3}`, `2k ≤ 4Bμ`. -/
theorem ct_near_ev (c₀ κ B : ℝ) (hc₀ : 0 < c₀) (hκ : 0 < κ) (hB : 0 < B) (τ R μ E : ℕ → ℝ) (k : ℕ → ℕ)
    (hτ : ∀ᶠ N in atTop, 0 ≤ τ N ∧ τ N ≤ c₀ * E N) (hR : ∀ᶠ N in atTop, 0 < R N)
    (hμ : ∀ᶠ N in atTop, 0 ≤ μ N) (hk : ∀ᶠ N in atTop, 2 * (k N : ℝ) ≤ 4 * B * μ N)
    (hN : ∀ᶠ N : ℕ in atTop, 1 ≤ N)
    (hacc : Tendsto (fun N : ℕ => E N ^ 2 * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)) / R N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, τ N ^ 2 * (2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) ≤ κ * R N / 2 := by
  have hlt : (0 : ℝ) < κ / (8 * B * c₀ ^ 2) := by positivity
  filter_upwards [hτ, hR, hμ, hk, hN, hacc.eventually (gt_mem_nhds hlt)] with N hτN hRN hμN hkN hN1 hY
  obtain ⟨h0, h1⟩ := hτN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hEN : 0 ≤ E N := by nlinarith
  -- the value of `2k/N / Rh²`
  have h23 : ((N : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ = (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_neg hNpos.le]; norm_num
  have hEq : 2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 =
      2 * (k N : ℝ) * ((N : ℝ)⁻¹ * (N : ℝ) ^ (2 / 3 : ℝ)) := by
    rw [ct_rpow_sq _ hNpos, ← h23]; ring
  have hG : 2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 ≤ 4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [hEq, ct_rpow_mul _ hNpos]
    have := mul_le_mul_of_nonneg_right hkN (Real.rpow_nonneg hNpos.le (-(1 / 3 : ℝ)))
    linarith
  have hG0 : 0 ≤ 2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by positivity
  have hτ2 : τ N ^ 2 ≤ (c₀ * E N) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hA : τ N ^ 2 * (2 * (k N : ℝ) / N / ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) ≤
      (c₀ * E N) ^ 2 * (4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
    apply mul_le_mul hτ2 (hG.trans (le_of_eq rfl)) hG0 (by positivity)
  -- the factor `E²μ N^{-1/3} = R · Y`
  have hY' : E N ^ 2 * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)) / R N < κ / (8 * B * c₀ ^ 2) := hY
  have hYR : E N ^ 2 * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)) < κ / (8 * B * c₀ ^ 2) * R N := by
    rw [div_lt_iff₀ hRN] at hY'; linarith
  have hfin : (c₀ * E N) ^ 2 * (4 * B * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) =
      4 * B * c₀ ^ 2 * (E N ^ 2 * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
  have hbound : 4 * B * c₀ ^ 2 * (E N ^ 2 * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ))) ≤ κ * R N / 2 := by
    have h8 : 4 * B * c₀ ^ 2 * (κ / (8 * B * c₀ ^ 2) * R N) = κ * R N / 2 := by
      field_simp; ring
    have hp : 0 < 4 * B * c₀ ^ 2 := by positivity
    calc 4 * B * c₀ ^ 2 * (E N ^ 2 * μ N * (N : ℝ) ^ (-(1 / 3 : ℝ)))
        ≤ 4 * B * c₀ ^ 2 * (κ / (8 * B * c₀ ^ 2) * R N) := mul_le_mul_of_nonneg_left hYR.le hp.le
      _ = κ * R N / 2 := h8
  linarith [hA, hfin, hbound]

/-- `τ w ≤ κR`, from the drift limit `(ε/S)·log²N/R → 0` and `τ ≤ c₀ ε/S`. -/
theorem ct_tauw_ev (c₀ κ : ℝ) (hc₀ : 0 < c₀) (hκ : 0 < κ) (τ R E : ℕ → ℝ) (D : ℕ → ℝ)
    (hτ : ∀ᶠ N in atTop, 0 ≤ τ N ∧ τ N ≤ c₀ * E N) (hR : ∀ᶠ N in atTop, 0 < R N)
    (hw : ∀ᶠ N in atTop, 0 ≤ D N)
    (hdrift : Tendsto (fun N => E N * D N / R N) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, τ N * D N ≤ κ * R N := by
  have hlt : (0 : ℝ) < κ / c₀ := by positivity
  filter_upwards [hτ, hR, hw, hdrift.eventually (gt_mem_nhds hlt)] with N hτN hRN hDN hX
  obtain ⟨h0, h1⟩ := hτN
  have hEN : 0 ≤ E N := by nlinarith
  have hX' : E N * D N < κ / c₀ * R N := (div_lt_iff₀ hRN).1 hX
  have h3 : c₀ * (κ / c₀ * R N) = κ * R N := by field_simp
  have h4 : c₀ * (E N * D N) < κ * R N := by
    have := mul_lt_mul_of_pos_left hX' hc₀
    rwa [h3] at this
  have hτD : τ N * D N ≤ c₀ * E N * D N := mul_le_mul_of_nonneg_right h1 hDN
  linarith

/-- `τ < min 1 T` eventually. -/
theorem ct_tau_small_ev (τ : ℕ → ℝ) (m : ℝ) (hm : 0 < m) (hτ : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ N in atTop, τ N < m :=
  hτ.eventually (gt_mem_nhds hm)

/-- `τ ≤ κ ε` eventually, from `S_μ → ∞`. -/
theorem ct_tau_kappa_ev (c₀ κ : ℝ) (hc₀ : 0 < c₀) (hκ : 0 < κ) (τ ε S : ℕ → ℝ)
    (hε : ∀ᶠ N in atTop, 0 < ε N) (hS : Tendsto S atTop atTop)
    (hτdef : ∀ᶠ N in atTop, 0 ≤ τ N ∧ τ N ≤ c₀ * (ε N / S N))
    (hSpos : ∀ᶠ N in atTop, 0 < S N) :
    ∀ᶠ N in atTop, τ N ≤ κ * ε N := by
  filter_upwards [hε, tendsto_atTop.1 hS (c₀ / κ), hτdef, hSpos] with N hεN hSN hτN hSp
  have h2 : c₀ * (ε N / S N) ≤ κ * ε N := by
    rw [mul_div_assoc', div_le_iff₀ hSp]
    have : c₀ / κ ≤ S N := hSN
    rw [div_le_iff₀ hκ] at this
    nlinarith
  exact hτN.2.trans h2

/-- `ε ≤ Rh = N^{-1/3}` and `ε ≤ 1` eventually, from `ε N^{1/3} → 0`. -/
theorem ct_eps_Rh_ev (ε : ℕ → ℝ) (hepsN : Tendsto (fun N : ℕ => ε N * (N : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, ε N ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  filter_upwards [hepsN.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), eventually_ge_atTop 1]
    with N hlt hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have e : ε N = (ε N * (N : ℝ) ^ (1 / 3 : ℝ)) * ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
    field_simp
  have hneg : (N : ℝ) ^ (-(1 / 3 : ℝ)) = ((N : ℝ) ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hNpos.le _
  rw [hneg, e]
  exact mul_le_of_le_one_left (inv_nonneg.2 hpow.le) hlt.le

/-- `2k ≤ N` eventually, from `μ/N → 0` and `2k ≤ 4Bμ`. -/
theorem ct_twok_ev (B : ℝ) (hB : 0 < B) (μ k : ℕ → ℝ)
    (hk : ∀ᶠ N : ℕ in atTop, 2 * k N ≤ 4 * B * μ N)
    (hmu : Tendsto (fun N : ℕ => μ N / N) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, 2 * k N ≤ N := by
  have hlt : (0 : ℝ) < 1 / (4 * B) := by positivity
  filter_upwards [hk, hmu.eventually (gt_mem_nhds hlt), eventually_ge_atTop 1] with N hkN hmN hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : μ N < N / (4 * B) := by
    rw [div_lt_iff₀ hNpos] at hmN
    have : μ N * (4 * B) < N := by
      have := mul_lt_mul_of_pos_right hmN (show (0 : ℝ) < 4 * B by positivity)
      rwa [show 1 / (4 * B) * N * (4 * B) = N by field_simp] at this
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h4 : 4 * B * μ N ≤ N := by
    have := mul_lt_mul_of_pos_left hm (show (0 : ℝ) < 4 * B by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  exact_mod_cast (show (2 * k N : ℝ) ≤ N from le_trans hkN h4)

/-- `log N ≥ 1` eventually (so `w = (log N)² ≥ 1`). -/
theorem ct_logw_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1

/-- The probability hypothesis `C₂(Rh³ + N R³ + e^{-c w}) ≤ 1/2` eventually. -/
theorem ct_prob_ev (C₂ c : ℝ) (hC : 0 < C₂) (hc : 0 < c) (R : ℕ → ℝ)
    (hR : Tendsto (fun N : ℕ => N * R N ^ 3) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, C₂ * (((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 + N * R N ^ 3 +
      Real.exp (-c * (Real.log N) ^ 2)) ≤ 1 / 2 := by
  have hRh : Tendsto (fun N : ℕ => ((N : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg_one]
    norm_num
  have hlog2 : Tendsto (fun N : ℕ => (Real.log N) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hexp : Tendsto (fun N : ℕ => Real.exp (-c * (Real.log N) ^ 2)) atTop (𝓝 0) := by
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog2.const_mul_atTop hc)
    simpa [Function.comp_def, neg_mul] using h2
  have hT := ((hRh.add hR).add hexp).const_mul C₂
  rw [add_zero, add_zero, mul_zero] at hT
  exact (hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun N h => h.le

/-- `N e^{-c(log N)²} ≤ 1` eventually. -/
theorem ct_expN_ev (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-c * (Real.log N) ^ 2) ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / c)] with N hN h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hL1 : 1 ≤ Real.log N * c := (div_le_iff₀ hc).1 h2
  have hL0 : 0 ≤ Real.log N := by nlinarith
  have e : (N : ℝ) * Real.exp (-c * (Real.log N) ^ 2) =
      Real.exp (Real.log N + -c * (Real.log N) ^ 2) := by
    rw [Real.exp_add, Real.exp_log hNpos]
  rw [e]
  apply Real.exp_le_one_iff.2
  nlinarith [mul_nonneg hL0 (sub_nonneg.2 hL1)]

end ChaosF.BarrierProofs
