module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace ThermalChaos.ChaosProofs
open Set Filter
open scoped Topology

/-- The old blueprint ce_arith's uniform vanishing bound for EVERY
1 ≤ j ≤ floor(κ log N) is impossible, already at j=1. -/
theorem ce_arith_uniform_impossible (c C κ : ℝ) (hC : 0 < C) :
    ¬ ∃ C' α : ℝ, 0 < C' ∧ 0 < α ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      1 ≤ ⌊κ * Real.log N⌋₊ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ ⌊κ * Real.log N⌋₊ →
        C * Real.exp (-c * j) + C * Real.exp (C * j) / N ≤ C' * (N:ℝ)^(-α)) := by
  rintro ⟨C',α,hC',hα,N₁,h⟩
  have ht : Tendsto (fun N : ℕ=>C'*(N:ℝ)^(-α)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul C'
  have hsmall := ht.eventually (gt_mem_nhds (show 0 < C*Real.exp (-c) by positivity))
  obtain ⟨n,hn⟩ := eventually_atTop.mp hsmall
  let N := max N₁ n
  have hN : N₁ ≤ N := le_max_left _ _
  have hN' : n ≤ N := le_max_right _ _
  have hbig := (h N hN).2 1 le_rfl (h N hN).1
  have hsmall' := hn N hN'
  simp only [Nat.cast_one,mul_one] at hbig
  have h0 : 0 ≤ C*Real.exp C/(N:ℝ) := by positivity
  linarith

/-- Correction: the polynomial estimate is for the terminal level only; the whole
level sum stays bounded. The former uniform-in-level estimate is false at j = 1. -/
theorem ce_arith (c C κ : ℝ) (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ) (hκ' : κ ≤ 1 / (12 * (C + 1))) :
    ∃ C' α : ℝ, 0 < C' ∧ 0 < α ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 1 ≤ ⌊κ * Real.log N⌋₊ ∧
      (C * Real.exp (-c * ⌊κ * Real.log N⌋₊) + C * Real.exp (C * ⌊κ * Real.log N⌋₊) / N ≤ C' * (N:ℝ)^(-α)) ∧
      C' * (N:ℝ)^(-α) ≤ 1/2 ∧
      ∑ j ∈ Finset.Icc 1 ⌊κ * Real.log N⌋₊, (C * Real.exp (-c * j) + C * Real.exp (C * j) / N) ≤ C' := by
  let α := min (c*κ) (11/12:ℝ)
  have hα : 0 < α := lt_min (mul_pos hc hκ) (by norm_num)
  let r := Real.exp (-c)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hrsub : 0 < 1-r := sub_pos.mpr hr1
  let C' := C*Real.exp c + C + C/(1-r) + 1
  have hC' : 0 < C' := by
    dsimp [C']; positivity
  have hCκ : C*κ ≤ 1/12 := by
    have h := (le_div_iff₀ (by positivity : 0 < 12*(C+1))).mp hκ'
    nlinarith
  have hJ : Tendsto (fun n : ℕ=>⌊κ*Real.log n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ)
  have hsmall : Tendsto (fun n : ℕ=>C'*(n:ℝ)^(-α)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul C'
  have hsumsmall : Tendsto (fun n : ℕ=>C*κ*(Real.log n*(n:ℝ)^(-(11/12:ℝ)))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<11/12)).tendsto_div_nhds_zero
    have h' := h.comp tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun n : ℕ=>Real.log n*(n:ℝ)^(-(11/12:ℝ))) atTop (𝓝 0) := by
      apply h'.congr'
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      change Real.log n/(n:ℝ)^(11/12:ℝ)=_
      rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
    simpa using hh.const_mul (C*κ)
  have he := (hJ.eventually (eventually_ge_atTop (1:ℕ))).and
    ((hsmall.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))).and
      ((hsumsmall.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and (eventually_ge_atTop (2:ℕ))))
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp he
  refine ⟨C',α,hC',hα,N₁,fun N hN=>?_⟩
  obtain ⟨hJ1,hhalf,hsum1,hN2⟩ := hN₁ N hN
  let J := ⌊κ*Real.log N⌋₊
  have hN0 : 0 < (N:ℝ) := by positivity
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hJle : (J:ℝ) ≤ κ*Real.log N := Nat.floor_le (by positivity)
  have hJlt : κ*Real.log N < (J:ℝ)+1 := Nat.lt_floor_add_one _
  have hfirst : C*Real.exp (-c*J) ≤ C*Real.exp c*(N:ℝ)^(-α) := by
    rw [Real.rpow_def_of_pos hN0]
    -- Rewrite the product of exponentials as one exponent.
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hαc : α ≤ c*κ := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hαc hlog,mul_lt_mul_of_pos_left hJlt hc]
  have hpow : (N:ℝ)^(1/12:ℝ)/(N:ℝ) = (N:ℝ)^(-(11/12:ℝ)) := by
    calc
      _ = (N:ℝ)^(1/12:ℝ)/(N:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_sub hN0]; norm_num
  have hsecond (j : ℕ) (hj : j ≤ J) : C*Real.exp (C*j)/N ≤ C*(N:ℝ)^(-(11/12:ℝ)) := by
    have hj' : (j:ℝ) ≤ J := by exact_mod_cast hj
    have hx : Real.exp (C*j) ≤ (N:ℝ)^(1/12:ℝ) := by
      rw [Real.rpow_def_of_pos hN0]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hj'.trans hJle) hC.le,mul_le_mul_of_nonneg_right hCκ hlog]
    calc
      _ ≤ C*(N:ℝ)^(1/12:ℝ)/N := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC.le) hN0.le
      _ = _ := by rw [mul_div_assoc,hpow]
  refine ⟨hJ1,?_,hhalf.le,?_⟩
  · have hα' : α ≤ 11/12 := min_le_right _ _
    have hp := Real.rpow_le_rpow_of_exponent_le hN1 (show -(11/12:ℝ)≤-α by linarith)
    have h := add_le_add hfirst ((hsecond J le_rfl).trans (mul_le_mul_of_nonneg_left hp hC.le))
    apply h.trans
    dsimp [C']
    rw [add_mul,add_mul,add_mul]
    have h0 : 0 ≤ C / (1-r) * (N:ℝ)^(-α) := by positivity
    have h1 : 0 ≤ (N:ℝ)^(-α) := by positivity
    linarith
  · rw [Finset.sum_add_distrib]
    have ha : (∑ j ∈ Finset.Icc 1 J, C*Real.exp (-c*j)) ≤ C/(1-r) := by
      have hs := summable_geometric_of_lt_one hr0 hr1
      rw [← Finset.mul_sum]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ hC.le
      have h := hs.sum_le_tsum (Finset.Icc 1 J) (fun j _=>pow_nonneg hr0 j)
      rw [tsum_geometric_of_lt_one hr0 hr1] at h
      calc
        _ = ∑ j ∈ Finset.Icc 1 J, r^j := by
          apply Finset.sum_congr rfl
          intro j hj
          dsimp [r]
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
        _ ≤ _ := h
    have hb : (∑ j ∈ Finset.Icc 1 J, C*Real.exp (C*j)/N) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ Finset.Icc 1 J, C*(N:ℝ)^(-(11/12:ℝ)) :=
          Finset.sum_le_sum (fun j hj=>hsecond j (Finset.mem_Icc.mp hj).2)
        _ = (J:ℝ)*(C*(N:ℝ)^(-(11/12:ℝ))) := by rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc]; simp
        _ ≤ C*κ*(Real.log N*(N:ℝ)^(-(11/12:ℝ))) := by
          have h := mul_le_mul_of_nonneg_right hJle (show 0≤C*(N:ℝ)^(-(11/12:ℝ)) by positivity)
          nlinarith only [h]
        _ ≤ 1 := hsum1.le
    exact (add_le_add ha hb).trans (by dsimp [C']; linarith [show 0≤C*Real.exp c by positivity])

end ThermalChaos.ChaosProofs
