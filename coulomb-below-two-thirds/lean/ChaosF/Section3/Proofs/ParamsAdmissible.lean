module

public import ChaosF.Section3.GroupsDefs

/-! # Part F, Section 3: admissibility of the table of parameters (proof of `params_admissible`) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

open ChaosF S3

/-- Absorption of constants: `K ≤ N^δ` for all large `N`. -/
lemma sp_absorb (K δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ (N : ℝ) ^ δ := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

lemma sp_sc_pos {N : ℕ} (hN : (2 : ℝ) ≤ N) (e : ℝ) : 0 < sc e N :=
  Real.rpow_pos_of_pos (by linarith) e

lemma sp_sc_log {N : ℕ} (hN : (2 : ℝ) ≤ N) (e : ℝ) : Real.log (sc e N) = e * Real.log N :=
  Real.log_rpow (by linarith) e

lemma sp_lik_log {N : ℕ} (hN : (2 : ℝ) ≤ N) : Real.log (likelihoodScale N) = 100315 / 1000000 * Real.log N := by
  unfold likelihoodScale
  rw [Real.log_rpow (by linarith)]
  simp only [eta]
  ring

lemma sp_sup_log (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) :
    Real.log (Sparse.Params.sup (params β N k) N) = (-(6 / 1000000 : ℝ) + (-80276 / 1000000) - (100315 / 1000000) / 2) * Real.log N := by
  have hp : (0 : ℝ) < likelihoodScale N := Real.rpow_pos_of_pos (by linarith) _
  have hn : (0 : ℝ) < (N : ℝ) ^ (-(6 * eta)) := Real.rpow_pos_of_pos (by linarith) _
  have hw := sp_sc_pos hN eW
  unfold Sparse.Params.sup
  simp only [params]
  rw [Real.log_div (mul_pos hn hw).ne' (Real.sqrt_pos.2 hp).ne', Real.log_mul hn.ne' hw.ne',
    Real.log_sqrt hp.le, Real.log_rpow (by linarith), sp_sc_log hN, sp_lik_log hN]
  simp only [eta, eW]
  ring

lemma sp_R0_log (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) (hk : 0 < k) :
    Real.log (Sparse.Params.R0 (params β N k) N) = (6 / 1000000 + 2 * (-(6 / 1000000 : ℝ) + (-80276 / 1000000) - (100315 / 1000000) / 2) - (-86549 / 1000000)) * Real.log N + Real.log k := by
  have hn : (0 : ℝ) < (N : ℝ) ^ (6 * eta) := Real.rpow_pos_of_pos (by linarith) _
  have hs : (0 : ℝ) < Sparse.Params.sup (params β N k) N := by
    unfold Sparse.Params.sup
    simp only [params]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (sp_sc_pos hN eW))
      (Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by linarith) _))
  have hw := sp_sc_pos hN eWr
  have hPk : (params β N k).k = k := rfl
  have hPW : (params β N k).Wr = sc eWr N := rfl
  have hPν : (params β N k).ν = 6 * eta := rfl
  unfold Sparse.Params.R0
  rw [hPν, hPk, hPW, Real.log_div (mul_pos (mul_pos hn hk) (pow_pos hs 2)).ne' hw.ne',
    Real.log_mul (mul_pos hn hk).ne' (pow_pos hs 2).ne', Real.log_mul hn.ne' hk.ne', Real.log_pow,
    Real.log_rpow (by linarith), sp_sup_log N hN β k, sp_sc_log hN]
  simp only [eta, eWr]
  push_cast
  ring

lemma sp_le_of_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Real.log x ≤ Real.log y) : x ≤ y :=
  (Real.log_le_log_iff hx hy).1 h

lemma sp_R1_log (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) :
    Real.log (Sparse.Params.R1 (params β N k) N) = (6 / 1000000 + (-80276 / 1000000)) * Real.log N := by
  have hPν : (params β N k).ν = 6 * eta := rfl
  have hPW : (params β N k).W = sc eW N := rfl
  unfold Sparse.Params.R1
  rw [hPν, hPW, Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (sp_sc_pos hN eW).ne',
    Real.log_rpow (by linarith), sp_sc_log hN]
  simp only [eta, eW]
  ring

lemma sp_R1_pos (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) : 0 < Sparse.Params.R1 (params β N k) N := by
  have hPν : (params β N k).ν = 6 * eta := rfl
  have hPW : (params β N k).W = sc eW N := rfl
  unfold Sparse.Params.R1
  rw [hPν, hPW]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (sp_sc_pos hN eW)

lemma sp_sup_pos (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) (hk : 0 < k) : 0 < Sparse.Params.sup (params β N k) N := by
  unfold Sparse.Params.sup
  simp only [params]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (sp_sc_pos hN eW))
    (Real.sqrt_pos.2 (Real.rpow_pos_of_pos (by linarith) _))

lemma sp_R0_pos (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) (hk : 0 < k) : 0 < Sparse.Params.R0 (params β N k) N := by
  have hPν : (params β N k).ν = 6 * eta := rfl
  have hPk : (params β N k).k = k := rfl
  have hPW : (params β N k).Wr = sc eWr N := rfl
  unfold Sparse.Params.R0
  rw [hPν, hPk, hPW]
  have hs := sp_sup_pos N hN β k hk
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hk) (pow_pos hs 2)) (sp_sc_pos hN eWr)

lemma sp_crowd_log (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) (hk : 0 < k) (V : ℝ) (hV : 0 < V) :
    Real.log (Sparse.Params.crowd (params β N k) N V) =
      -(6 / 1000000) * Real.log N + (Real.log V - (-(6 / 1000000 : ℝ) + (-80276 / 1000000) - (100315 / 1000000) / 2) * Real.log N)
        + (2 * Real.log (max V (Sparse.Params.R1 (params β N k) N)) - (-80276 / 1000000) * Real.log N
          - Real.log (Sparse.Params.R0 (params β N k) N)) := by
  have hPν : (params β N k).ν = 6 * eta := rfl
  have hPW : (params β N k).W = sc eW N := rfl
  have hn : (0 : ℝ) < (N : ℝ) ^ (-(6 * eta)) := Real.rpow_pos_of_pos (by linarith) _
  have hs := sp_sup_pos N hN β k hk
  have hR0 := sp_R0_pos N hN β k hk
  have hM : 0 < max V (Sparse.Params.R1 (params β N k) N) := lt_max_of_lt_left hV
  have hW := sp_sc_pos hN eW
  unfold Sparse.Params.crowd
  rw [hPν, hPW, Real.log_mul (mul_pos hn (div_pos hV hs)).ne' (div_pos (pow_pos hM 2) (mul_pos hW hR0)).ne',
    Real.log_mul hn.ne' (div_pos hV hs).ne', Real.log_div hV.ne' hs.ne', Real.log_div (pow_pos hM 2).ne' (mul_pos hW hR0).ne',
    Real.log_mul hW.ne' hR0.ne', Real.log_pow, Real.log_rpow (by linarith), sp_sc_log hN,
    sp_sup_log N hN β k]
  simp only [eta, eW]
  push_cast
  ring

lemma sp_params_eq (N : ℕ) (β k : ℝ) :
    (params β N k).H = sc eH N ∧ (params β N k).Wr = sc eWr N ∧ (params β N k).W = sc eW N ∧
      (params β N k).ε = (N : ℝ) ^ (-β) ∧ (params β N k).p = likelihoodScale N ∧ (params β N k).k = k ∧
      (params β N k).ν = 6 * eta :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The standing log bundle: `L = log N`, `s = log k ∈ [P L, P L + log C₁]`, `log 2 ≥ 0`, `log C₁ ≥ 0`, and the absorption bound. -/
structure SpBundle (N : ℕ) (C₁ k : ℝ) : Prop where
  hN : (2 : ℝ) ≤ N
  hk : 0 < k
  hs1 : 100315 / 1000000 * Real.log N ≤ Real.log k
  hs2 : Real.log k ≤ 100315 / 1000000 * Real.log N + Real.log C₁
  hC : 0 ≤ Real.log C₁
  hl2 : 0 ≤ Real.log 2
  hK : 4 * Real.log 2 + 4 * Real.log C₁ ≤ Real.log N / 100

lemma sp_f_s_le (N : ℕ) (hN : (2 : ℝ) ≤ N) (β : ℝ) (hβ : BetaRange β) (k : ℝ) (hk : 0 < k) :
    Real.sqrt (charge N / (params β N k).ε) ≤ Sparse.Params.sup (params β N k) N := by
  obtain ⟨-, -, -, hε, -, -, -⟩ := sp_params_eq N β k
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hb : β * Real.log N ≤ 739 / 1000 * Real.log N := mul_le_mul_of_nonneg_right hβ.2 hL.le
  have hs := sp_sup_pos N hN β k hk
  rw [Real.sqrt_le_iff]
  refine ⟨hs.le, ?_⟩
  have hεpos : 0 < (N : ℝ) ^ (-β) := Real.rpow_pos_of_pos (by linarith) _
  have hq : (0 : ℝ) < charge N := inv_pos.2 (by linarith)
  rw [hε]
  apply sp_le_of_log (div_pos hq hεpos) (pow_pos hs 2)
  have hq' : charge N = (N : ℝ)⁻¹ := rfl
  rw [hq', Real.log_div (inv_pos.2 (by linarith)).ne' hεpos.ne', Real.log_inv, Real.log_rpow (by linarith),
    Real.log_pow, sp_sup_log N hN β k]
  push_cast
  linarith

lemma sp_f_H_Wr (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) :
    (params β N k).H ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) * (params β N k).Wr := by
  obtain ⟨hH, hWr, -⟩ := sp_params_eq N β k
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  rw [hH, hWr]
  apply sp_le_of_log (sp_sc_pos hN _) (mul_pos (sp_sc_pos hN _) (sp_sc_pos hN _))
  rw [Real.log_mul (sp_sc_pos hN _).ne' (sp_sc_pos hN _).ne', sp_sc_log hN, sp_sc_log hN, sp_sc_log hN]
  simp only [eH, eWr, eta]
  linarith

lemma sp_f_Wr_W (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) :
    (params β N k).Wr ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) * (params β N k).W := by
  obtain ⟨-, hWr, hW, -⟩ := sp_params_eq N β k
  rw [hWr, hW]
  apply sp_le_of_log (sp_sc_pos hN _) (mul_pos (sp_sc_pos hN _) (sp_sc_pos hN _))
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  rw [Real.log_mul (sp_sc_pos hN _).ne' (sp_sc_pos hN _).ne', sp_sc_log hN, sp_sc_log hN, sp_sc_log hN]
  simp only [eW, eWr, eta]
  linarith

lemma sp_f_eps (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) (hβ : BetaRange β) :
    (params β N k).ε ≤ (params β N k).H * (params β N k).Wr := by
  obtain ⟨hH, hWr, -, hε, -⟩ := sp_params_eq N β k
  rw [hH, hWr, hε]
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hb : 7 / 10 * Real.log N ≤ β * Real.log N := mul_le_mul_of_nonneg_right hβ.1 hL.le
  apply sp_le_of_log (Real.rpow_pos_of_pos (by linarith) _) (mul_pos (sp_sc_pos hN _) (sp_sc_pos hN _))
  rw [Real.log_mul (sp_sc_pos hN _).ne' (sp_sc_pos hN _).ne', Real.log_rpow (by linarith), sp_sc_log hN, sp_sc_log hN]
  simp only [eH, eWr, eta]
  linarith

lemma sp_f_spatial (N : ℕ) (C₁ β k : ℝ) (hS : SpBundle N C₁ k) :
    k * charge N / ((params β N k).H * (params β N k).Wr ^ 3) ≤ (N : ℝ) ^ (-(params β N k).ν) := by
  have hN := hS.hN
  obtain ⟨hH, hWr, -, -, -, -, hν⟩ := sp_params_eq N β k
  rw [hH, hWr, hν]
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hNi : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hd : (0 : ℝ) < sc eH N * sc eWr N ^ 3 := mul_pos (sp_sc_pos hN _) (pow_pos (sp_sc_pos hN _) 3)
  rw [hq]
  apply sp_le_of_log (div_pos (mul_pos hS.hk hNi) hd) (Real.rpow_pos_of_pos (by linarith) _)
  rw [Real.log_div (mul_pos hS.hk hNi).ne' hd.ne', Real.log_mul hS.hk.ne' hNi.ne', Real.log_inv,
    Real.log_mul (sp_sc_pos hN _).ne' (pow_pos (sp_sc_pos hN _) 3).ne', Real.log_pow, sp_sc_log hN, sp_sc_log hN,
    Real.log_rpow (by linarith)]
  simp only [eH, eWr, eta]
  push_cast
  have := hS.hs2
  have := hS.hK
  have := hS.hC
  have := hS.hl2
  linarith

lemma sp_Rmax_pos (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) (hk : 0 < k) : 0 < Sparse.Params.Rmax (params β N k) N := by
  unfold Sparse.Params.Rmax
  have hPν : (params β N k).ν = 6 * eta := rfl
  rw [hPν]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (sp_R0_pos N hN β k hk)

lemma sp_Rmax_log (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) (hk : 0 < k) :
    Real.log (2 * Sparse.Params.Rmax (params β N k) N) = Real.log 2 + 6 / 1000000 * Real.log N + Real.log (Sparse.Params.R0 (params β N k) N) := by
  have hPν : (params β N k).ν = 6 * eta := rfl
  have hR0 := sp_R0_pos N hN β k hk
  have hn : (0 : ℝ) < (N : ℝ) ^ (6 * eta) := Real.rpow_pos_of_pos (by linarith) _
  unfold Sparse.Params.Rmax
  rw [hPν, Real.log_mul (by norm_num) (mul_pos hn hR0).ne', Real.log_mul hn.ne' hR0.ne', Real.log_rpow (by linarith)]
  simp only [eta]
  ring

lemma sp_crowd_pos (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) (hk : 0 < k) (V : ℝ) (hV : 0 < V) :
    0 < Sparse.Params.crowd (params β N k) N V := by
  have hPν : (params β N k).ν = 6 * eta := rfl
  have hPW : (params β N k).W = sc eW N := rfl
  have hn : (0 : ℝ) < (N : ℝ) ^ (-(6 * eta)) := Real.rpow_pos_of_pos (by linarith) _
  have hs := sp_sup_pos N hN β k hk
  have hR0 := sp_R0_pos N hN β k hk
  have hM : 0 < max V (Sparse.Params.R1 (params β N k) N) := lt_max_of_lt_left hV
  have hW := sp_sc_pos hN eW
  unfold Sparse.Params.crowd
  rw [hPν, hPW]
  exact mul_pos (mul_pos hn (div_pos hV hs)) (div_pos (pow_pos hM 2) (mul_pos hW hR0))

lemma sp_f_W_R0 (N : ℕ) (C₁ β k : ℝ) (hS : SpBundle N C₁ k) :
    (N : ℝ) ^ (2 * (params β N k).ν) * (params β N k).W ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) * Sparse.Params.R0 (params β N k) N := by
  obtain ⟨hN, hk, hs1, -, -, -, -⟩ := hS
  obtain ⟨-, -, hW, -, -, -, hν⟩ := sp_params_eq N β k
  rw [hν, hW]
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  apply sp_le_of_log (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (sp_sc_pos hN _))
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (sp_R0_pos N hN β k hk))
  rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (sp_sc_pos hN _).ne', Real.log_rpow (by linarith),
    Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (sp_R0_pos N hN β k hk).ne', Real.log_rpow (by linarith),
    sp_R0_log N hN β k hk, sp_sc_log hN]
  simp only [eW, eWr, eta]
  linarith

lemma sp_f_ratio (N : ℕ) (hN : (2 : ℝ) ≤ N) (β k : ℝ) :
    ((params β N k).W / (params β N k).Wr) ^ 3 ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) * Real.sqrt (params β N k).p := by
  obtain ⟨-, hWr, hW, -, hp, -⟩ := sp_params_eq N β k
  rw [hW, hWr, hp]
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hlp : (0 : ℝ) < likelihoodScale N := Real.rpow_pos_of_pos (by linarith) _
  have hsq : (0 : ℝ) < Real.sqrt (likelihoodScale N) := Real.sqrt_pos.2 hlp
  apply sp_le_of_log (pow_pos (div_pos (sp_sc_pos hN _) (sp_sc_pos hN _)) 3)
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hsq)
  rw [Real.log_pow, Real.log_div (sp_sc_pos hN _).ne' (sp_sc_pos hN _).ne', Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' hsq.ne',
    Real.log_rpow (by linarith), Real.log_sqrt hlp.le, sp_sc_log hN, sp_sc_log hN, sp_lik_log hN]
  simp only [eW, eWr, eta]
  push_cast
  linarith

lemma sp_f_crowd_max (N : ℕ) (C₁ β k : ℝ) (hS : SpBundle N C₁ k) :
    Sparse.Params.crowd (params β N k) N (2 * Sparse.Params.Rmax (params β N k) N) ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) * (params β N k).p := by
  obtain ⟨hN, hk, hs1, hs2, hC, hl2, hK⟩ := hS
  obtain ⟨-, -, -, -, hp, -⟩ := sp_params_eq N β k
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hR1 := sp_R1_pos N hN β k
  have hV : 0 < 2 * Sparse.Params.Rmax (params β N k) N := by linarith [sp_Rmax_pos N hN β k hk]
  have hRle : Sparse.Params.R1 (params β N k) N ≤ 2 * Sparse.Params.Rmax (params β N k) N := by
    apply sp_le_of_log hR1 hV
    rw [sp_R1_log N hN β k, sp_Rmax_log N hN β k hk, sp_R0_log N hN β k hk]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    linarith
  apply sp_le_of_log (sp_crowd_pos N hN β k hk _ hV) (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by rw [hp]; exact Real.rpow_pos_of_pos (by linarith) _))
  rw [sp_crowd_log N hN β k hk _ hV, max_eq_left hRle, Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (by rw [hp]; exact (Real.rpow_pos_of_pos (by linarith) _).ne'), Real.log_rpow (by linarith), hp, sp_lik_log hN]
  rw [sp_Rmax_log N hN β k hk, sp_R0_log N hN β k hk]
  push_cast
  linarith

lemma sp_f_crowd_min (N : ℕ) (C₁ β k : ℝ) (hS : SpBundle N C₁ k) :
    (N : ℝ) ^ (1 / 1000 : ℝ) ≤ Sparse.Params.crowd (params β N k) N (params β N k).Wr := by
  obtain ⟨hN, hk, hs1, hs2, hC, hl2, hK⟩ := hS
  obtain ⟨-, hWr, -⟩ := sp_params_eq N β k
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hWpos : 0 < (params β N k).Wr := by rw [hWr]; exact sp_sc_pos hN _
  have hle : (params β N k).Wr ≤ Sparse.Params.R1 (params β N k) N := by
    apply sp_le_of_log hWpos (sp_R1_pos N hN β k)
    rw [hWr, sp_sc_log hN, sp_R1_log N hN β k]
    simp only [eWr, eW, eta]
    linarith
  apply sp_le_of_log (Real.rpow_pos_of_pos (by linarith) _) (sp_crowd_pos N hN β k hk _ hWpos)
  rw [Real.log_rpow (by linarith), sp_crowd_log N hN β k hk _ hWpos, max_eq_right hle, sp_R1_log N hN β k,
    sp_R0_log N hN β k hk, hWr, sp_sc_log hN]
  simp only [eWr, eW, eta]
  linarith

lemma sp_alg_B (H N R1 V crow : ℝ) (hH : H ≠ 0) (hR1 : R1 ≠ 0) (hV : V ≠ 0) (hc : crow ≠ 0) :
    H * (1 + N * (H * (R1 / V)) ^ 3 * V ^ 6) / (H * (R1 / V) * crow) =
      V / (R1 * crow) + N * H ^ 3 * R1 ^ 2 * V ^ 4 / crow := by
  field_simp

lemma sp_log_B2 (a b c d e : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    Real.log (a * b ^ 3 * c ^ 2 * d ^ 4 / e) = Real.log a + 3 * Real.log b + 2 * Real.log c + 4 * Real.log d - Real.log e := by
  simp [Real.log_div, Real.log_mul, Real.log_pow, ha.ne', hb.ne', hc.ne', hd.ne', he.ne']

lemma sp_last_B (N : ℕ) (C₁ β k : ℝ) (hS : SpBundle N C₁ k) (V : ℝ) (hV1 : sc eWr N ≤ V) (hV2 : V ≤ 2 * Sparse.Params.Rmax (params β N k) N)
    (hB : Sparse.Params.R1 (params β N k) N ≤ V) :
    sc eH N * (1 + N * (sc eH N * (Sparse.Params.R1 (params β N k) N / V)) ^ 3 * V ^ 6) /
      (sc eH N * (Sparse.Params.R1 (params β N k) N / V) * Sparse.Params.crowd (params β N k) N V) ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) := by
  obtain ⟨hN, hk, hs1, hs2, hC, hl2, hK⟩ := hS
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hWr := sp_sc_pos hN eWr
  have hVpos : 0 < V := lt_of_lt_of_le hWr hV1
  have hR1 := sp_R1_pos N hN β k
  have hcr := sp_crowd_pos N hN β k hk V hVpos
  have hH := sp_sc_pos hN eH
  have hlB : Real.log (Sparse.Params.R1 (params β N k) N) ≤ Real.log V := Real.log_le_log hR1 hB
  rw [sp_R1_log N hN β k] at hlB
  have hlV2 : Real.log V ≤ Real.log 2 + 6 / 1000000 * Real.log N + Real.log (Sparse.Params.R0 (params β N k) N) := by
    have := Real.log_le_log hVpos hV2
    rwa [sp_Rmax_log N hN β k hk] at this
  rw [sp_R0_log N hN β k hk] at hlV2
  have hlV1 : -86549 / 1000000 * Real.log N ≤ Real.log V := by
    have := Real.log_le_log hWr hV1
    rw [sp_sc_log hN] at this
    simp only [eWr, eta] at this
    linarith
  have hmax : max V (Sparse.Params.R1 (params β N k) N) = V := max_eq_left hB
  rw [sp_alg_B (sc eH N) N (Sparse.Params.R1 (params β N k) N) V _ hH.ne' hR1.ne' hVpos.ne' hcr.ne']
  have hN1 : (0 : ℝ) < N := by linarith
  have h1 : V / (Sparse.Params.R1 (params β N k) N * Sparse.Params.crowd (params β N k) N V) ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) / 2 := by
    apply sp_le_of_log (div_pos hVpos (mul_pos hR1 hcr)) (div_pos (Real.rpow_pos_of_pos hN1 _) two_pos)
    rw [Real.log_div hVpos.ne' (mul_pos hR1 hcr).ne', Real.log_mul hR1.ne' hcr.ne', Real.log_div (Real.rpow_pos_of_pos hN1 _).ne' two_ne_zero,
      Real.log_rpow hN1, sp_crowd_log N hN β k hk V hVpos, hmax, sp_R1_log N hN β k, sp_R0_log N hN β k hk]
    linarith
  have h2 : (N : ℝ) * sc eH N ^ 3 * (Sparse.Params.R1 (params β N k) N) ^ 2 * V ^ 4 / Sparse.Params.crowd (params β N k) N V ≤
      (N : ℝ) ^ (-(1 / 1000 : ℝ)) / 2 := by
    apply sp_le_of_log (div_pos (by positivity) hcr) (div_pos (Real.rpow_pos_of_pos hN1 _) two_pos)
    rw [sp_log_B2 _ _ _ _ _ hN1 hH (hR1) hVpos hcr, Real.log_div (Real.rpow_pos_of_pos hN1 _).ne' two_ne_zero,
      Real.log_rpow hN1, sp_crowd_log N hN β k hk V hVpos, hmax, sp_R1_log N hN β k, sp_R0_log N hN β k hk, sp_sc_log hN]
    simp only [eH, eWr, eW, eta]
    linarith
  linarith

lemma sp_log_A2 (a b d e : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    Real.log (a * b ^ 3 * d ^ 6 / e) = Real.log a + 3 * Real.log b + 6 * Real.log d - Real.log e := by
  simp [Real.log_div, Real.log_mul, Real.log_pow, ha.ne', hb.ne', hd.ne', he.ne']

lemma sp_last_A (N : ℕ) (C₁ β k : ℝ) (hS : SpBundle N C₁ k) (V : ℝ) (hV1 : sc eWr N ≤ V)
    (hA : V ≤ Sparse.Params.R1 (params β N k) N) :
    sc eH N * (1 + N * sc eH N ^ 3 * V ^ 6) / (sc eH N * Sparse.Params.crowd (params β N k) N V) ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) := by
  obtain ⟨hN, hk, hs1, hs2, hC, hl2, hK⟩ := hS
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hWr := sp_sc_pos hN eWr
  have hVpos : 0 < V := lt_of_lt_of_le hWr hV1
  have hR1 := sp_R1_pos N hN β k
  have hcr := sp_crowd_pos N hN β k hk V hVpos
  have hH := sp_sc_pos hN eH
  have hN1 : (0 : ℝ) < N := by linarith
  have hlA : Real.log V ≤ Real.log (Sparse.Params.R1 (params β N k) N) := Real.log_le_log hVpos hA
  rw [sp_R1_log N hN β k] at hlA
  have hlV1 : -86549 / 1000000 * Real.log N ≤ Real.log V := by
    have := Real.log_le_log hWr hV1
    rw [sp_sc_log hN] at this
    simp only [eWr, eta] at this
    linarith
  have hmax : max V (Sparse.Params.R1 (params β N k) N) = Sparse.Params.R1 (params β N k) N := max_eq_right hA
  rw [mul_div_mul_left _ _ hH.ne', add_div]
  have hcpos : 0 < Sparse.Params.crowd (params β N k) N V := hcr
  have h1 : 1 / Sparse.Params.crowd (params β N k) N V ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) / 2 := by
    apply sp_le_of_log (div_pos one_pos hcpos) (div_pos (Real.rpow_pos_of_pos hN1 _) two_pos)
    rw [Real.log_div one_ne_zero hcpos.ne', Real.log_one, Real.log_div (Real.rpow_pos_of_pos hN1 _).ne' two_ne_zero,
      Real.log_rpow hN1, sp_crowd_log N hN β k hk V hVpos, hmax, sp_R1_log N hN β k, sp_R0_log N hN β k hk]
    linarith
  have h2 : (N : ℝ) * sc eH N ^ 3 * V ^ 6 / Sparse.Params.crowd (params β N k) N V ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) / 2 := by
    apply sp_le_of_log (div_pos (mul_pos (mul_pos hN1 (pow_pos hH 3)) (pow_pos hVpos 6)) hcr)
      (div_pos (Real.rpow_pos_of_pos hN1 _) two_pos)
    rw [sp_log_A2 _ _ _ _ hN1 hH hVpos hcr, Real.log_div (Real.rpow_pos_of_pos hN1 _).ne' two_ne_zero,
      Real.log_rpow hN1, sp_crowd_log N hN β k hk V hVpos, hmax, sp_R1_log N hN β k, sp_R0_log N hN β k hk, sp_sc_log hN]
    simp only [eH, eWr, eW, eta]
    linarith
  linarith

lemma sp_le_rpow {N x e : ℝ} (hN : 0 < N) (hx : 0 < x) (h : Real.log x ≤ e * Real.log N) : x ≤ N ^ e := by
  rw [← Real.log_le_log_iff hx (Real.rpow_pos_of_pos hN _), Real.log_rpow hN]
  exact h

lemma sp_rpow_le {N x e : ℝ} (hN : 0 < N) (hx : 0 < x) (h : e * Real.log N ≤ Real.log x) : N ^ e ≤ x := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hN _) hx, Real.log_rpow hN]
  exact h

lemma sp_poly (N : ℕ) (C₁ β k : ℝ) (hβ : BetaRange β) (hS : SpBundle N C₁ k) :
    ∀ x ∈ ({(params β N k).p, (params β N k).k, (params β N k).ε, (params β N k).H, (params β N k).Wr, (params β N k).W} : Set ℝ),
      (N : ℝ) ^ (-((2 : ℕ) : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ ((2 : ℕ) : ℝ) := by
  obtain ⟨hN, hk, hs1, hs2, hC, hl2, hK⟩ := hS
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hlik : 0 < likelihoodScale N := Real.rpow_pos_of_pos hN0 _
  have hlik' : Real.log (likelihoodScale N) = 100315 / 1000000 * Real.log N := sp_lik_log hN
  have hb1 : β * Real.log N ≤ 739 / 1000 * Real.log N := mul_le_mul_of_nonneg_right hβ.2 hL.le
  have hb0 : 7 / 10 * Real.log N ≤ β * Real.log N := mul_le_mul_of_nonneg_right hβ.1 hL.le
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  push_cast
  rcases hx with h | h | h | h | h | h
  · rw [h, show (params β N k).p = likelihoodScale N from rfl]
    exact ⟨sp_rpow_le hN0 hlik (by rw [hlik']; linarith), sp_le_rpow hN0 hlik (by rw [hlik']; linarith)⟩
  · rw [h, show (params β N k).k = k from rfl]
    exact ⟨sp_rpow_le hN0 hk (by linarith), sp_le_rpow hN0 hk (by linarith)⟩
  · rw [h, show (params β N k).ε = (N : ℝ) ^ (-β) from rfl]
    have hεp := Real.rpow_pos_of_pos hN0 (-β)
    exact ⟨sp_rpow_le hN0 hεp (by rw [Real.log_rpow hN0]; linarith), sp_le_rpow hN0 hεp (by rw [Real.log_rpow hN0]; linarith)⟩
  · rw [h, show (params β N k).H = sc eH N from rfl]
    have hx := sp_sc_pos hN eH
    simp only [sc] at hx ⊢
    exact ⟨sp_rpow_le hN0 hx (by rw [Real.log_rpow hN0]; simp only [eH, eta]; linarith),
      sp_le_rpow hN0 hx (by rw [Real.log_rpow hN0]; simp only [eH, eta]; linarith)⟩
  · rw [h, show (params β N k).Wr = sc eWr N from rfl]
    have hx := sp_sc_pos hN eWr
    simp only [sc] at hx ⊢
    exact ⟨sp_rpow_le hN0 hx (by rw [Real.log_rpow hN0]; simp only [eWr, eta]; linarith),
      sp_le_rpow hN0 hx (by rw [Real.log_rpow hN0]; simp only [eWr, eta]; linarith)⟩
  · rw [h, show (params β N k).W = sc eW N from rfl]
    have hx := sp_sc_pos hN eW
    simp only [sc] at hx ⊢
    exact ⟨sp_rpow_le hN0 hx (by rw [Real.log_rpow hN0]; simp only [eW, eta]; linarith),
      sp_le_rpow hN0 hx (by rw [Real.log_rpow hN0]; simp only [eW, eta]; linarith)⟩

/-- **Admissibility of the table** (proof of `params_admissible`). -/
theorem params_admissible_proof (C₁ : ℝ) (hC₁ : 1 ≤ C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
      (params β N k).Admissible N c C₁ m ∧
      ∀ V, sc eWr N ≤ V → V ≤ 2 * (params β N k).Rmax N →
        sc eH N * markMean (params β N k) N V / ((params β N k).HV N V * (params β N k).crowd N V) ≤ (N : ℝ) ^ (-c) := by
  obtain ⟨N₁, hN₁⟩ := sp_absorb (16 * C₁ ^ 4) (1 / 100) (by norm_num)
  refine ⟨1 / 1000, by norm_num, 2, max N₁ 2, fun N hN hN2 β hβ k hk1 hk2 => ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hlik : 0 < likelihoodScale N := Real.rpow_pos_of_pos hN0 _
  have hk : 0 < k := lt_of_lt_of_le hlik hk1
  have hC1 : 0 < C₁ := by linarith
  have hK0 := hN₁ N (le_trans (le_max_left _ _) hN)
  have hlogK := Real.log_le_log (mul_pos (by norm_num) (pow_pos hC1 4)) hK0
  rw [Real.log_rpow hN0, Real.log_mul (by norm_num) (pow_pos hC1 4).ne', Real.log_pow] at hlogK
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [h16] at hlogK
  have hs1 : 100315 / 1000000 * Real.log N ≤ Real.log k := by
    have := Real.log_le_log hlik hk1
    rwa [sp_lik_log hN'] at this
  have hs2 : Real.log k ≤ 100315 / 1000000 * Real.log N + Real.log C₁ := by
    have := Real.log_le_log hk hk2
    rw [Real.log_mul hC1.ne' hlik.ne', sp_lik_log hN'] at this
    linarith
  have hS : SpBundle N C₁ k :=
    ⟨hN', hk, hs1, hs2, Real.log_nonneg hC₁, Real.log_nonneg (by norm_num), by push_cast at hlogK; linarith⟩
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hpos : 0 < (params β N k).p ∧ 1 ≤ (params β N k).k ∧ 0 < (params β N k).ε ∧ 0 < (params β N k).H ∧
      0 < (params β N k).Wr ∧ 0 < (params β N k).W := by
    have hone : (1 : ℝ) ≤ likelihoodScale N := Real.one_le_rpow hN1 (by simp only [eta]; norm_num)
    refine ⟨hlik, le_trans hone hk1, Real.rpow_pos_of_pos hN0 _,
      sp_sc_pos hN' eH, sp_sc_pos hN' eWr, sp_sc_pos hN' eW⟩
  have hH1 : (params β N k).H ≤ 1 := by
    show sc eH N ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by simp only [eH, eta]; norm_num)
  have hkp : (params β N k).k ≤ C₁ * (params β N k).p ∧ (params β N k).p ≤ C₁ * (params β N k).k :=
    ⟨hk2, le_trans hk1 (le_mul_of_one_le_left hk.le hC₁)⟩
  have hadm : (params β N k).Admissible N (1 / 1000) C₁ 2 :=
    ⟨hpos, sp_poly N C₁ β k hβ hS, hH1, hkp, sp_f_s_le N hN' β hβ k hk, sp_f_H_Wr N hN' β k,
      sp_f_Wr_W N hN' β k, sp_f_eps N hN' β k hβ, sp_f_spatial N C₁ β k hS, sp_f_W_R0 N C₁ β k hS,
      sp_f_crowd_max N C₁ β k hS, sp_f_ratio N hN' β k, sp_f_crowd_min N C₁ β k hS⟩
  refine ⟨hadm, fun V hV1 hV2 => ?_⟩
  have hVpos : 0 < V := lt_of_lt_of_le (sp_sc_pos hN' eWr) hV1
  rcases le_total V (Sparse.Params.R1 (params β N k) N) with hA | hB
  · have key := sp_last_A N C₁ β k hS V hV1 hA
    unfold markMean Sparse.Params.HV
    rw [min_eq_left ((one_le_div hVpos).2 hA), mul_one]
    exact key
  · unfold markMean Sparse.Params.HV
    rw [min_eq_right ((div_le_one hVpos).2 hB)]
    exact sp_last_B N C₁ β k hS V hV1 hV2 hB

end ChaosF.Proofs

end
