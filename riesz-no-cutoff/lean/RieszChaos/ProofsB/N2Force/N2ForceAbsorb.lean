module

public import RieszChaos.ProofsB.N2Force.N2ForceTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# N2: eventual absorption helpers for the force-weighted bounds
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma shellMidScaleData_eventually_twoB_le_L {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, 2 * (sc z).B N ≤ (sc z).L N := by
  have hδ : 0 < scData.delta := scData.delta_pos
  obtain ⟨C, hC0, hC⟩ := scData.B_little_L
  have hsmall : ∀ᶠ N : ℕ in atTop,
      2 * (C + 1) * (N : ℝ) ^ (-scData.delta) ≤ 1 :=
    eventually_mul_rpow_neg_le hδ (by positivity) zero_lt_one
  filter_upwards [shellMidScaleData_eventually_basic scData, hC, hsmall,
    eventually_ge_atTop 1] with N hbasic hBLN hsm hN1
  intro z hz
  obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B⟩ := hbasic z hz
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNpow0 : 0 ≤ (N : ℝ) ^ (-scData.delta) := Real.rpow_nonneg hNpos.le _
  have hBle : (sc z).B N ≤ (C + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N := by
    calc (sc z).B N ≤ C * (N : ℝ) ^ (-scData.delta) * (sc z).L N := hBLN z hz
      _ ≤ (C + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N := by
          refine mul_le_mul_of_nonneg_right ?_ hLpos.le
          exact mul_le_mul_of_nonneg_right (by linarith) hNpow0
  have hmul : 2 * (C + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N ≤ (sc z).L N := by
    calc 2 * (C + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N
        = (2 * (C + 1) * (N : ℝ) ^ (-scData.delta)) * (sc z).L N := by ring
      _ ≤ 1 * (sc z).L N := mul_le_mul_of_nonneg_right hsm hLpos.le
      _ = (sc z).L N := one_mul _
  have htwo : 2 * (sc z).B N ≤
      2 * (C + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N := by
    calc 2 * (sc z).B N ≤ 2 * ((C + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N) :=
          mul_le_mul_of_nonneg_left hBle (by norm_num)
      _ = 2 * (C + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N := by ring
  exact htwo.trans hmul

lemma eventually_shellJ_mul_log_le {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
        (1 + Real.log (1 / (sc z).c N)) ≤ C * (N : ℝ) ^ η := by
  set e : ℝ := η / 2 with hedef
  have hepos : 0 < e := by positivity
  obtain ⟨Cj, hCj0, hJ⟩ := shellMidScaleData_eventually_shellJ_le scData hepos
  obtain ⟨Cpow, hpow⟩ := scData.uniform_power_lower
  let p : ℝ := max Cpow 0
  have hp0 : 0 ≤ p := le_max_right _ _
  have hlow : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, (N : ℝ) ^ (-p) ≤ (sc z).c N := by
    filter_upwards [hpow, eventually_ge_atTop 1] with N hN hN1
    intro z hz
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    obtain ⟨hrle, hhle, hcle, hBle, hLle, hele, hnule⟩ := hN z hz
    by_cases hC : 0 ≤ Cpow
    · have hp_eq : p = Cpow := by simp [p, max_eq_left hC]
      simpa [hp_eq] using hcle
    · have hneg : Cpow < 0 := lt_of_not_ge hC
      have hp_eq : p = 0 := by simp [p, max_eq_right hneg.le]
      have h1le : (1 : ℝ) ≤ (N : ℝ) ^ (-Cpow) := Real.one_le_rpow hN1r (by linarith)
      have h2le : (1 : ℝ) ≤ (sc z).c N := h1le.trans hcle
      simpa [hp_eq] using h2le
  have hlogN : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (1 / e) * (N : ℝ) ^ e := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h := Real.log_le_rpow_div (x := (N : ℝ)) hNpos.le hepos
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ e / e := h
      _ = (1 / e) * (N : ℝ) ^ e := by ring
  have hboundlog : ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      1 + Real.log (1 / (sc z).c N) ≤ (1 + p * (1 / e)) * (N : ℝ) ^ e := by
    filter_upwards [shellMidScaleData_eventually_basic scData, hlow, hlogN,
      eventually_ge_atTop 1] with N hbasic hlowN hlogN hN1
    intro z hz
    obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B⟩ := hbasic z hz
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hBle1 : (sc z).B N ≤ 1 := by linarith [hBL, hL1]
    have hc1 : (sc z).c N ≤ 1 := hcB.trans hBle1
    have hinv_le : 1 / (sc z).c N ≤ (N : ℝ) ^ p := by
      rw [div_le_iff₀ hcpos]
      have hNp0 : 0 ≤ (N : ℝ) ^ p := Real.rpow_nonneg hNpos.le _
      have heq : (N : ℝ) ^ p * (N : ℝ) ^ (-p) = 1 := by
        rw [← Real.rpow_add hNpos]
        simp
      calc (1 : ℝ) = (N : ℝ) ^ p * (N : ℝ) ^ (-p) := heq.symm
        _ = (N : ℝ) ^ (-p) * (N : ℝ) ^ p := by ring
        _ ≤ (sc z).c N * (N : ℝ) ^ p := mul_le_mul_of_nonneg_right (hlowN z hz) hNp0
        _ = (N : ℝ) ^ p * (sc z).c N := by ring
    have hlog_le : Real.log (1 / (sc z).c N) ≤ Real.log ((N : ℝ) ^ p) :=
      Real.log_le_log (by positivity) hinv_le
    have hlog_eq : Real.log ((N : ℝ) ^ p) = p * Real.log (N : ℝ) :=
      Real.log_rpow hNpos p
    have hp_log : p * Real.log (N : ℝ) ≤ p * ((1 / e) * (N : ℝ) ^ e) :=
      mul_le_mul_of_nonneg_left hlogN hp0
    have hNe1 : (1 : ℝ) ≤ (N : ℝ) ^ e := Real.one_le_rpow (by exact_mod_cast hN1) hepos.le
    have hpcoef0 : 0 ≤ p * (1 / e) := by positivity
    have h1 : 1 + p * ((1 / e) * (N : ℝ) ^ e) ≤ (1 + p * (1 / e)) * (N : ℝ) ^ e := by
      have h2 : p * ((1 / e) * (N : ℝ) ^ e) = (p * (1 / e)) * (N : ℝ) ^ e := by ring
      rw [h2]
      nlinarith [hNe1, hpcoef0, Real.rpow_nonneg hNpos.le e]
    calc 1 + Real.log (1 / (sc z).c N)
        ≤ 1 + p * Real.log (N : ℝ) := by linarith [hlog_le, hlog_eq]
      _ ≤ 1 + p * ((1 / e) * (N : ℝ) ^ e) := by linarith [hp_log]
      _ = 1 + p * ((1 / e) * (N : ℝ) ^ e) := rfl
      _ ≤ (1 + p * (1 / e)) * (N : ℝ) ^ e := h1
  let C : ℝ := Cj * (1 + p * (1 / e))
  have hC0 : 0 ≤ C := by
    have : 0 ≤ 1 + p * (1 / e) := by positivity
    positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hJ, hboundlog, shellMidScaleData_eventually_basic scData,
    eventually_ge_atTop 1] with N hJN hlogN' hbasic hN1
  intro z hz
  obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B⟩ := hbasic z hz
  have hBle1 : (sc z).B N ≤ 1 := by linarith [hBL, hL1]
  have hc1 : (sc z).c N ≤ 1 := hcB.trans hBle1
  have hlog_nonneg : 0 ≤ 1 + Real.log (1 / (sc z).c N) := by
    have hlog : 0 ≤ Real.log (1 / (sc z).c N) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hcpos]
      nlinarith
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hJ0 : 0 ≤ (shellJ ((sc z).B N) ((sc z).c N) : ℝ) := Nat.cast_nonneg _
  have hright0 : 0 ≤ (1 + p * (1 / e)) * (N : ℝ) ^ e := by
    have : 0 ≤ 1 + p * (1 / e) := by positivity
    positivity
  calc (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
        (1 + Real.log (1 / (sc z).c N))
      ≤ (Cj * (N : ℝ) ^ e) * ((1 + p * (1 / e)) * (N : ℝ) ^ e) :=
        mul_le_mul (hJN z hz) (hlogN' z hz) hlog_nonneg (by positivity)
    _ = C * (N : ℝ) ^ (2 * e) := by
        dsimp only [C]
        have hpow2 : (N : ℝ) ^ e * (N : ℝ) ^ e = (N : ℝ) ^ (2 * e) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
        calc Cj * (N : ℝ) ^ e * ((1 + p * (1 / e)) * (N : ℝ) ^ e)
            = Cj * (1 + p * (1 / e)) * ((N : ℝ) ^ e * (N : ℝ) ^ e) := by ring
          _ = Cj * (1 + p * (1 / e)) * (N : ℝ) ^ (2 * e) := by rw [hpow2]
    _ = C * (N : ℝ) ^ η := by
        dsimp only [C]
        rw [show 2 * e = η by rw [hedef]; ring]
