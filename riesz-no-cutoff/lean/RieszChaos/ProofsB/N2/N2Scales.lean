module

public import RieszChaos.ProofsB.N2.N2Shell
public import RieszChaos.Estimates.MidScaleShell

/-!
# N2: consequences of `ShellMidScaleData` used by the row estimates

Uniform eventual positivity, order and shell-count bounds for the scale
families `sc : ℝ → MidScales` satisfying `ShellMidScaleData K sc`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace RieszChaos.N2

open RieszChaos

lemma eventually_mul_rpow_neg_le {p : ℝ} (hp : 0 < p) {K u : ℝ} (hK : 0 ≤ K) (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ (-p) ≤ u := by
  have h0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-p)) atTop (𝓝 (K * 0)) :=
    h0.const_mul K
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (Iio_mem_nhds hu)] with N hN
  exact le_of_lt hN

lemma eventually_scale_lt_one {p : ℝ} (hp : 0 < p) {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ (-p) ≤ u :=
  eventually_mul_rpow_neg_le hp hK.le hu

/-- Pointwise shell-count bound with an explicit constant. -/
lemma shellJ_le_pointwise {B c p η : ℝ} {N : ℕ} (hp : 0 ≤ p) (hη : 0 < η)
    (hN1 : 1 ≤ N) (hpos : 0 < B ∧ 0 < c) (hB1 : B ≤ 1)
    (hlow : (N : ℝ) ^ (-p) ≤ c) :
    (shellJ B c : ℝ) ≤ (2 + p / (Real.log 2 * η)) * (N : ℝ) ^ η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set J := shellJ B c with hJdef
  by_cases hJ0 : J = 0
  · rw [hJ0]
    have hNpow : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
    have hC0 : 0 ≤ 2 + p / (Real.log 2 * η) := by positivity
    simpa using mul_nonneg hC0 hNpow
  · have hJpos : 0 < J := Nat.pos_of_ne_zero hJ0
    have hmin := shellJ_min hpos.1 hpos.2 (j := J - 1) (by omega)
    set K := J - 1 with hK
    have hKJ : J = K + 1 := by omega
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) _
    have hhalf : (1 / 2 : ℝ) ^ K = ((2 : ℝ) ^ K)⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
    have hshell : shellA B K = 2 * B * ((2 : ℝ) ^ K)⁻¹ := by
      unfold shellA
      rw [hhalf]
    rw [hshell] at hmin
    have hmul : c * (2 : ℝ) ^ K < 2 * B := by
      have h := mul_lt_mul_of_pos_right hmin hpowpos
      calc c * (2 : ℝ) ^ K < (2 * B * ((2 : ℝ) ^ K)⁻¹) * (2 : ℝ) ^ K := h
        _ = 2 * B := by field_simp [ne_of_gt hpowpos]
    have hmul2 : c * (2 : ℝ) ^ K < 2 := by linarith
    have hpowJ : (2 : ℝ) ^ K * 2 = (2 : ℝ) ^ J := by rw [hKJ, pow_succ]
    have hcJ : c * (2 : ℝ) ^ J < 4 := by
      rw [← hpowJ]
      nlinarith [hmul2, hpowpos, hpos.2.le]
    have hlowJ : (N : ℝ) ^ (-p) * (2 : ℝ) ^ J ≤ 4 := by
      have hpowJpos : 0 ≤ (2 : ℝ) ^ J := (pow_pos (by norm_num) J).le
      have h1 := mul_le_mul_of_nonneg_right hlow hpowJpos
      have h2 := mul_le_mul_of_nonneg_right (le_of_lt hcJ) hpos.2.le
      linarith
    have hNpow_mul : (N : ℝ) ^ (-p) * (N : ℝ) ^ p = 1 := by
      rw [← Real.rpow_add hNpos, show -p + p = 0 by ring, Real.rpow_zero]
    have hJle : (2 : ℝ) ^ J ≤ 4 * (N : ℝ) ^ p := by
      have hNp : 0 ≤ (N : ℝ) ^ p := Real.rpow_nonneg hNpos.le p
      have h1 := mul_le_mul_of_nonneg_right hlowJ hNp
      have hEq : ((N : ℝ) ^ (-p) * (2 : ℝ) ^ J) * (N : ℝ) ^ p = (2 : ℝ) ^ J := by
        calc ((N : ℝ) ^ (-p) * (2 : ℝ) ^ J) * (N : ℝ) ^ p
            = ((N : ℝ) ^ (-p) * (N : ℝ) ^ p) * (2 : ℝ) ^ J := by ring
          _ = (2 : ℝ) ^ J := by rw [hNpow_mul, one_mul]
      rwa [hEq] at h1
    have hlog := Real.log_le_log (pow_pos (by norm_num) J) hJle
    have hlog2 : Real.log ((2 : ℝ) ^ J) = (J : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    rw [hlog2, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      (ne_of_gt (Real.rpow_pos_of_pos hNpos p)), Real.log_rpow hNpos p] at hlog
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog4] at hlog
    have hlogN : Real.log (N : ℝ) ≤ (N : ℝ) ^ η / η := Real.log_le_rpow_div hNpos.le hη
    have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hN1) hη.le
    have hfinal : (J : ℝ) * Real.log 2 ≤
        (2 + p / (Real.log 2 * η)) * Real.log 2 * (N : ℝ) ^ η := by
      have h1 : p * Real.log (N : ℝ) ≤ p * ((N : ℝ) ^ η / η) :=
        mul_le_mul_of_nonneg_left hlogN hp
      have h2 : 2 * Real.log 2 ≤ 2 * Real.log 2 * (N : ℝ) ^ η := by
        nlinarith [hl2, hNpow1]
      have h3 : 2 * Real.log 2 * (N : ℝ) ^ η + p * ((N : ℝ) ^ η / η) =
          (2 + p / (Real.log 2 * η)) * Real.log 2 * (N : ℝ) ^ η := by
        field_simp [hl2.ne', hη.ne']
      linarith
    have hfinal2 : (J : ℝ) * Real.log 2 ≤
        ((2 + p / (Real.log 2 * η)) * (N : ℝ) ^ η) * Real.log 2 := by
      calc (J : ℝ) * Real.log 2
          ≤ (2 + p / (Real.log 2 * η)) * Real.log 2 * (N : ℝ) ^ η := hfinal
        _ = ((2 + p / (Real.log 2 * η)) * (N : ℝ) ^ η) * Real.log 2 := by ring
    exact (mul_le_mul_iff_of_pos_right hl2).mp hfinal2

/-! ## Uniform eventual scale facts -/

/-- Eventual positivity and the basic scale order for a compact shell family. -/
lemma shellMidScaleData_eventually_basic {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      0 < (sc z).B N ∧ 0 < (sc z).c N ∧ 0 < (sc z).L N ∧ 0 < (sc z).nu N ∧
        (sc z).c N ≤ (sc z).B N ∧ (sc z).B N ≤ (sc z).L N ∧
        (sc z).L N ≤ 1 ∧ (sc z).nu N ≤ 1 ∧ 2 * (sc z).B N ≤ 1 := by
  have hδ : 0 < scData.delta := scData.delta_pos
  obtain ⟨Cch, hCch0, hCch⟩ := scData.c_little_B
  obtain ⟨CBL, hCBL0, hCBL⟩ := scData.B_little_L
  obtain ⟨CLh, hCLh0, hCLh⟩ := scData.L_little_h
  obtain ⟨Ch, hCh0, hCh⟩ := scData.h_little
  obtain ⟨Cnu, hCnu0, hCnu⟩ := scData.nu_little_one
  have h1 : ∀ᶠ N : ℕ in atTop, Cch * (N : ℝ) ^ (-scData.delta) ≤ 1 :=
    eventually_mul_rpow_neg_le hδ hCch0 zero_lt_one
  have h2 : ∀ᶠ N : ℕ in atTop, CBL * (N : ℝ) ^ (-scData.delta) ≤ 1 :=
    eventually_mul_rpow_neg_le hδ hCBL0 zero_lt_one
  have h3 : ∀ᶠ N : ℕ in atTop,
      (CLh + 1) * (Ch + 1) * (N : ℝ) ^ (-(scData.delta + scData.delta)) ≤ 1 :=
    eventually_scale_lt_one (add_pos hδ hδ) (by positivity) zero_lt_one
  have h4 : ∀ᶠ N : ℕ in atTop, (CBL + 1) * (N : ℝ) ^ (-scData.delta) ≤ 1 / 2 :=
    eventually_mul_rpow_neg_le hδ (by positivity) (by norm_num)
  have h5 : ∀ᶠ N : ℕ in atTop, Cnu * (N : ℝ) ^ (-scData.delta) ≤ 1 :=
    eventually_mul_rpow_neg_le hδ hCnu0 zero_lt_one
  filter_upwards [scData.positive_lengths, hCch, h1, hCBL, h2, hCLh, hCh, h3,
    h4, hCnu, h5, eventually_ge_atTop 1]
    with N hpos hCchN h1N hCBLN h2N hCLhN hChN h3N h4N hCnuN h5N hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  intro z hz
  have hrpos : 0 < (sc z).r N := (hpos z hz).1
  have hhpos : 0 < (sc z).h N := (hpos z hz).2.1
  have hcpos : 0 < (sc z).c N := (hpos z hz).2.2.1
  have hBpos : 0 < (sc z).B N := (hpos z hz).2.2.2.1
  have hLpos : 0 < (sc z).L N := (hpos z hz).2.2.2.2.1
  have hnupos : 0 < (sc z).nu N := (hpos z hz).2.2.2.2.2.2
  have hh := hChN z hz
  simp only [mul_one] at hh
  have hcnu := hCnuN z hz
  simp only [mul_one] at hcnu
  have hcB : (sc z).c N ≤ (sc z).B N := by
    have hle := hCchN z hz
    calc (sc z).c N ≤ (Cch * (N : ℝ) ^ (-scData.delta)) * (sc z).B N := hle
      _ ≤ 1 * (sc z).B N := mul_le_mul_of_nonneg_right h1N hBpos.le
      _ = (sc z).B N := one_mul _
  have hBL : (sc z).B N ≤ (sc z).L N := by
    have hle := hCBLN z hz
    calc (sc z).B N ≤ (CBL * (N : ℝ) ^ (-scData.delta)) * (sc z).L N := hle
      _ ≤ 1 * (sc z).L N := mul_le_mul_of_nonneg_right h2N hLpos.le
      _ = (sc z).L N := one_mul _
  have hLbound : (sc z).L N ≤
      (CLh + 1) * (Ch + 1) * (N : ℝ) ^ (-(scData.delta + scData.delta)) := by
    have hLh := hCLhN z hz
    have hLle : (sc z).L N ≤ (CLh + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).h N := by
      calc (sc z).L N ≤ CLh * (N : ℝ) ^ (-scData.delta) * (sc z).h N := hLh
        _ ≤ (CLh + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).h N := by gcongr; linarith
    have hhle : (sc z).h N ≤ (Ch + 1) * (N : ℝ) ^ (-scData.delta) := by
      calc (sc z).h N ≤ Ch * (N : ℝ) ^ (-scData.delta) := hh
        _ ≤ (Ch + 1) * (N : ℝ) ^ (-scData.delta) := by gcongr; linarith
    calc (sc z).L N
        ≤ (CLh + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).h N := hLle
      _ ≤ (CLh + 1) * (N : ℝ) ^ (-scData.delta) *
            ((Ch + 1) * (N : ℝ) ^ (-scData.delta)) := by gcongr
      _ = (CLh + 1) * (Ch + 1) *
            ((N : ℝ) ^ (-scData.delta) * (N : ℝ) ^ (-scData.delta)) := by ring
      _ = (CLh + 1) * (Ch + 1) *
            (N : ℝ) ^ (-(scData.delta + scData.delta)) := by
          rw [← Real.rpow_add hNpos]
          congr 3
          ring
  have hLle1 : (sc z).L N ≤ 1 := hLbound.trans h3N
  have hBle_half : (sc z).B N ≤ 1 / 2 := by
    have hBLen := hCBLN z hz
    have hBle : (sc z).B N ≤ (CBL + 1) * (N : ℝ) ^ (-scData.delta) := by
      calc (sc z).B N ≤ CBL * (N : ℝ) ^ (-scData.delta) * (sc z).L N := hBLen
        _ ≤ (CBL + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N := by gcongr; linarith
        _ ≤ (CBL + 1) * (N : ℝ) ^ (-scData.delta) * 1 := by gcongr
        _ = (CBL + 1) * (N : ℝ) ^ (-scData.delta) := mul_one _
    exact hBle.trans h4N
  refine ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hLle1, ?_, ?_⟩
  · exact hcnu.trans h5N
  · linarith

/-- Uniform shell-count bound for a compact shell family. -/
lemma shellMidScaleData_eventually_shellJ_le {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ C * (N : ℝ) ^ η := by
  obtain ⟨Cpow, hpow⟩ := scData.uniform_power_lower
  let p : ℝ := max Cpow 0
  have hp0 : 0 ≤ p := le_max_right _ _
  refine ⟨2 + p / (Real.log 2 * η), by positivity, ?_⟩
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
  filter_upwards [shellMidScaleData_eventually_basic scData, hlow, eventually_ge_atTop 1]
    with N hbasic hlowN hN1
  intro z hz
  obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B⟩ := hbasic z hz
  exact shellJ_le_pointwise hp0 hη hN1 ⟨hBpos, hcpos⟩ (by linarith) (hlowN z hz)

end RieszChaos.N2
