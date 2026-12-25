module

public import ChaosF.Final.Proofs.TrjNum

/-! # Part F, `trj_small`: scalar facts for the assembly (brief item (3)(c)-(d); prefix `trj_`)

* `trj_dyadic`: for `ε ≤ r` there is `α` with `r ≤ ε 2^α ≤ 2r` (the dyadic scale of the visits).
* `trj_rpow_dom`: a power `N^b` dominates `K N^a` eventually when `a < b`.
* `trj_hdelta`: `C (log 2N)^m N^{-20700 η} ≤ 1/2` eventually (the hypothesis `hδ` of `trj_step_count`).
* `trj_scH_eq`, `trj_scd_eq`: the scales as real powers. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

theorem trj_dyadic {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) :
    ∃ α : ℕ, r ≤ ε * 2 ^ α ∧ ε * 2 ^ α ≤ 2 * r := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / ε) (by norm_num : (1 : ℝ) < 2)
  have hex : ∃ α : ℕ, r ≤ ε * 2 ^ α := ⟨n, by
    have := (div_lt_iff₀ hε).1 hn
    rw [mul_comm]
    exact this.le⟩
  obtain ⟨α, hα, hmin⟩ : ∃ α : ℕ, r ≤ ε * 2 ^ α ∧ ∀ β < α, ¬ r ≤ ε * 2 ^ β :=
    ⟨Nat.find hex, Nat.find_spec hex, fun β hβ => Nat.find_min hex hβ⟩
  refine ⟨α, hα, ?_⟩
  rcases Nat.eq_zero_or_pos α with h0 | hpos
  · rw [h0]
    simp only [pow_zero, mul_one]
    linarith
  · obtain ⟨β, hβ⟩ : ∃ β, α = β + 1 := ⟨α - 1, by omega⟩
    have hnot : ε * 2 ^ β < r := lt_of_not_ge (hmin β (by omega))
    rw [hβ, pow_succ]
    have : ε * (2 ^ β * 2) = 2 * (ε * 2 ^ β) := by ring
    linarith

theorem trj_rpow_dom (a b K : ℝ) (hab : a < b) :
    ∀ᶠ N : ℕ in Filter.atTop, K * (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.2 hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop K, Filter.eventually_ge_atTop 1] with N hK hN1
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  have hsplit : (N : ℝ) ^ b = (N : ℝ) ^ a * (N : ℝ) ^ (b - a) := by
    rw [← Real.rpow_add hx0]; ring_nf
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hx0.le _)

theorem trj_scH_eq (N : ℕ) : ChaosF.scH N = (N : ℝ) ^ ((-260880 : ℝ) * ChaosF.eta) := by
  unfold ChaosF.scH ChaosF.powScale
  congr 1
  push_cast
  ring

theorem trj_scd_eq (N : ℕ) : ChaosF.scd N = (N : ℝ) ^ ((-370559 : ℝ) * ChaosF.eta) := by
  unfold ChaosF.scd ChaosF.powScale
  congr 1
  push_cast
  ring

theorem trj_hdelta_pow (N : ℕ) : ChaosF.powScale (-20700) N = (N : ℝ) ^ ((-20700 : ℝ) * ChaosF.eta) := by
  unfold ChaosF.powScale
  congr 1
  push_cast
  ring

theorem trj_hdelta (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, C * ChaosF.logScale N ^ m * ChaosF.powScale (-20700) N ≤ 1 / 2 := by
  have hLM := trj_log_pow m
  set x : ℝ := (1 : ℝ) / 100 + (-20700 : ℝ) * ChaosF.eta with hx
  have hxneg : x < 0 := by rw [hx]; unfold ChaosF.eta; norm_num
  have hy : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ x) Filter.atTop (nhds 0) := by
    have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < -x by linarith)).comp tendsto_natCast_atTop_atTop
    rw [neg_neg] at this
    exact this
  have hpos : (0 : ℝ) < 1 / (4 * C + 4) := by positivity
  filter_upwards [hLM, (tendsto_order.1 hy).2 _ hpos, Filter.eventually_ge_atTop 1] with N hL hyN hN1
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  have hlog : ChaosF.logScale N ^ m = Real.log (2 * (N : ℝ)) ^ m := rfl
  rw [hlog, trj_hdelta_pow]
  have hP : (0 : ℝ) ≤ (N : ℝ) ^ ((-20700 : ℝ) * ChaosF.eta) := Real.rpow_nonneg hx0.le _
  have hsplit : (N : ℝ) ^ x = (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((-20700 : ℝ) * ChaosF.eta) :=
    Real.rpow_add hx0 _ _
  have hy0 : (0 : ℝ) ≤ (N : ℝ) ^ x := Real.rpow_nonneg hx0.le _
  have h1 : C * Real.log (2 * (N : ℝ)) ^ m * (N : ℝ) ^ ((-20700 : ℝ) * ChaosF.eta) ≤
      C * (2 * (N : ℝ) ^ ((1 : ℝ) / 100)) * (N : ℝ) ^ ((-20700 : ℝ) * ChaosF.eta) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hC) hP
  have h2 : C * (2 * (N : ℝ) ^ ((1 : ℝ) / 100)) * (N : ℝ) ^ ((-20700 : ℝ) * ChaosF.eta) =
      2 * C * (N : ℝ) ^ x := by
    rw [hsplit]; ring
  have hyk : (N : ℝ) ^ x * (4 * C + 4) < 1 := by
    rwa [lt_div_iff₀ (by linarith)] at hyN
  nlinarith

end ChaosF.Proofs
