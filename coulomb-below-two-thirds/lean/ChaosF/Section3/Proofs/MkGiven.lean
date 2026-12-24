module

public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.Proofs.MkFree
public import ChaosF.Section3.Proofs.ParamsAdmissible

/-! # Part F, Section 3: the hypotheses `ad:given` of the sparse lemma on a prefix (FILE MkGiven, prefix `mk_`)

`mk_given`: on a prefix `(n,t)`, the fixed set `A = before n` with the physical path satisfies `Sparse.Given` for the parameters `D.par`
and the exterior acceleration `Work.acc`.  The work bounds come from `Work.fixed_bounds` (the Prop `FixedStmt`), the regular counts from
`RefTests.marks` through the free-label estimates `ec_free` and `mk_free_slab`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Powers of `N` absorb constants (`N^δ ≥ K` for large `N`). -/
lemma mg_absorb (K δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K ≤ (N : ℝ) ^ δ := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

/-- `log(2N)^p ≤ K N^c` for every power `p` and every `c > 0`. -/
lemma mg_log_pow (p : ℕ) (c : ℝ) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → logScale N ^ p ≤ K * (N : ℝ) ^ c := by
  set ε : ℝ := c / (2 * (p + 1)) with hεdef
  have hε : 0 < ε := by positivity
  refine ⟨(2 : ℝ) ^ (c / 2) / ε ^ p, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h2N : (1 : ℝ) ≤ 2 * N := by linarith
  have hL0 : 0 ≤ logScale N := by unfold logScale RepulsiveChaos.logScale; exact Real.log_nonneg h2N
  have hL : logScale N ≤ (2 * (N : ℝ)) ^ ε / ε := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_rpow_div (by linarith) hε
  have hpos : (0 : ℝ) < 2 * N := by linarith
  calc logScale N ^ p ≤ ((2 * (N : ℝ)) ^ ε / ε) ^ p := pow_le_pow_left₀ hL0 hL p
    _ = (2 * (N : ℝ)) ^ (ε * p) / ε ^ p := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    _ ≤ (2 * (N : ℝ)) ^ (c / 2) / ε ^ p := by
        refine div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2N ?_) (by positivity)
        rw [hεdef]
        have : ε * p ≤ c / 2 := by
          rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact this
    _ = (2 : ℝ) ^ (c / 2) / ε ^ p * (N : ℝ) ^ (c / 2) := by
        rw [Real.mul_rpow (x := 2) (y := (N : ℝ)) (by norm_num) (by positivity)]
        ring
    _ ≤ (2 : ℝ) ^ (c / 2) / ε ^ p * (N : ℝ) ^ c := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)


/-- The sizes `V` of `IsSize` lie below `2 R_max` once `W_r ≤ R_max`. -/
lemma mg_V_le (P : Sparse.Params) (N : ℕ) (V : ℝ) (hsz : P.IsSize N V) (hWr : P.Wr ≤ 2 * P.Rmax N) : V ≤ 2 * P.Rmax N := by
  obtain ⟨l, rfl, hl⟩ := hsz
  cases l with
  | zero => simpa using hWr
  | succ l' =>
    rcases hl with h | hl
    · exact absurd h (Nat.succ_ne_zero _)
    · simp only [Nat.add_sub_cancel] at hl
      have : (2 : ℝ) ^ (l' + 1) * P.Wr = 2 * (2 ^ l' * P.Wr) := by ring
      rw [this]
      linarith

/-- `W_r ≤ 2 R_max`, from `W_r ≤ W ≤ N^{2ν} W ≤ N^{-c} R_0 ≤ R_max`. -/
lemma mg_Wr_le (P : Sparse.Params) (N : ℕ) (c C₁ : ℝ) (m : ℕ) (hA : P.Admissible N c C₁ m) (hN1 : (1 : ℝ) ≤ N)
    (hc : 0 < c) (hν : 0 ≤ P.ν) (hR0 : 0 < P.R0 N) (hW : 0 < P.W) : P.Wr ≤ 2 * P.Rmax N := by
  have hnc : (N : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hWr : P.Wr ≤ P.W := hA.Wr_W.trans (mul_le_of_le_one_left hW.le hnc)
  have hW2 : P.W ≤ (N : ℝ) ^ (2 * P.ν) * P.W :=
    le_mul_of_one_le_left hW.le (Real.one_le_rpow hN1 (by linarith))
  have hR := hA.W_R0
  have hR0' : (N : ℝ) ^ (-c) * P.R0 N ≤ P.R0 N := mul_le_of_le_one_left hR0.le hnc
  have hRm : P.R0 N ≤ P.Rmax N := by
    unfold Sparse.Params.Rmax
    exact le_mul_of_one_le_left hR0.le (Real.one_le_rpow hN1 hν)
  linarith

/-- The absorption: `CR L⁴⁰ markMean ≤ crowd` for the sizes `sc eWr ≤ V ≤ 2 R_max`, once `N` is large. -/
lemma mg_crowd (CR : ℝ) (hCR : 1 ≤ CR) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ k : ℝ,
    likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N → ∀ V : ℝ, sc eWr N ≤ V → V ≤ 2 * (params β N k).Rmax N →
      CR * logScale N ^ 40 * markMean (params β N k) N V ≤ (params β N k).crowd N V := by
  obtain ⟨c, hc, m, N₁, h⟩ := params_admissible_proof CR hCR
  obtain ⟨K, hK, hLK⟩ := mg_log_pow 40 (c / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := mg_absorb (CR * K) (c / 2) (by positivity)
  refine ⟨max N₁ (max N₂ 2), fun N hN hN2 β hβ k hk1 hk2 V hV1 hV2 => ?_⟩
  have h1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have h2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨_, hratio⟩ := h N h1 hN2 β hβ k hk1 hk2
  have hlik : 0 < likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
  have hk : 0 < k := lt_of_lt_of_le hlik hk1
  have hWr0 : 0 < sc eWr N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hV0 : 0 < V := lt_of_lt_of_le hWr0 hV1
  have hH : 0 < sc eH N := sp_sc_pos hN' eH
  have hR1 : 0 < (params β N k).R1 N := sp_R1_pos N hN' β k
  have hHV : 0 < (params β N k).HV N V := by
    unfold Sparse.Params.HV
    exact mul_pos hH (lt_min one_pos (div_pos hR1 hV0))
  have hHVle : (params β N k).HV N V ≤ sc eH N := by
    unfold Sparse.Params.HV
    exact mul_le_of_le_one_right hH.le (min_le_left _ _)
  have hY : 0 < (params β N k).crowd N V := sp_crowd_pos N hN' β k hk V hV0
  have hratio' := (div_le_iff₀ (mul_pos hHV hY)).1 (hratio V hV1 hV2)
  have hnc0 : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hN0.le _
  have h3 : (N : ℝ) ^ (-c) * (params β N k).HV N V * (params β N k).crowd N V ≤
      (N : ℝ) ^ (-c) * sc eH N * (params β N k).crowd N V :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHVle hnc0) hY.le
  have hX : markMean (params β N k) N V ≤ (N : ℝ) ^ (-c) * (params β N k).crowd N V := by
    have : sc eH N * markMean (params β N k) N V ≤ sc eH N * ((N : ℝ) ^ (-c) * (params β N k).crowd N V) := by
      linarith
    exact le_of_mul_le_mul_left this hH
  have hq : (0 : ℝ) ≤ (N : ℝ) ^ (c / 2) := Real.rpow_nonneg hN0.le _
  have hqr : (N : ℝ) ^ (c / 2) * (N : ℝ) ^ (-(c / 2)) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have hNc : (N : ℝ) ^ (-c) = (N : ℝ) ^ (-(c / 2)) * (N : ℝ) ^ (-(c / 2)) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hL40 := hLK N hN2
  have hCK := hN₂ N h2
  have hXnn : 0 ≤ markMean (params β N k) N V := by unfold markMean; positivity
  have hCR0 : 0 ≤ CR := by linarith
  set q := (N : ℝ) ^ (c / 2)
  set r := (N : ℝ) ^ (-(c / 2))
  set Y := (params β N k).crowd N V
  set X := markMean (params β N k) N V
  rw [hNc] at hX
  calc CR * logScale N ^ 40 * X ≤ CR * (K * q) * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL40 hCR0) hXnn
    _ ≤ CR * (K * q) * (r * r * Y) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = (CR * K) * (q * (r * r * Y)) := by ring
    _ ≤ q * (q * (r * r * Y)) := mul_le_mul_of_nonneg_right hCK (by positivity)
    _ = (q * r) * (q * r) * Y := by ring
    _ = Y := by rw [hqr]; ring

end Proofs

end ChaosF
