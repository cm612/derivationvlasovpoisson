module

public import RieszChaos.ProofsB.E4Disc.ChainingPrime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma sqrt_two_inv_le_four_fifths : (Real.sqrt 2)⁻¹ ≤ (4 / 5 : ℝ) := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hge : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [show (Real.sqrt 2)⁻¹ = 1 / Real.sqrt 2 by rw [one_div]]
  rw [div_le_iff₀ hpos]
  nlinarith

lemma sqrt_pow_two (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (n : ℝ) * (1 / 2) = (1 / 2) * (n : ℝ) by ring]
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.rpow_natCast]

lemma geom_sum_le_five {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 4 / 5) (K : ℕ) :
    (∑ m ∈ Finset.range K, q ^ m) ≤ 5 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hq1 : q ≠ 1 := by linarith
    rw [geom_sum_eq hq1 K]
    have hqK0 : 0 ≤ q ^ K := pow_nonneg hq0 K
    have hqK1 : q ^ K ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have hden : (0 : ℝ) < 1 - q := by linarith
    have heq : (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) := by
      have h1 : q - 1 ≠ 0 := by linarith
      have h2 : (1 : ℝ) - q ≠ 0 := by linarith
      rw [div_eq_div_iff h1 h2]
      ring
    rw [heq]
    have hnum0 : 0 ≤ 1 - q ^ K := by linarith
    have hnum1 : 1 - q ^ K ≤ 1 := by linarith
    calc (1 - q ^ K) / (1 - q)
        ≤ 1 / (1 - q) := div_le_div_of_nonneg_right hnum1 hden.le
      _ ≤ 1 / (1 - 4 / 5) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          linarith
      _ = 5 := by norm_num

/-- Bound on the dyadic chaining sums used for the terminal supremum, with a
constant uniform in `d`. -/
lemma dyad_weight_sum_le {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ (L : ℝ), 0 < L → L ≤ T → ∀ K : ℕ,
      (∑ n ∈ Finset.range K,
        Real.sqrt (2 * (2 : ℝ) ^ n) *
          min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)) ≤
        C * (1 + Real.log (1 / d)) := by
  rcases hT.eq_or_lt with rfl | hTpos
  · refine ⟨1, by norm_num, ?_⟩
    intro d hd hd1 L hL hLT K
    linarith
  have hlog2pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  let κ : ℝ := Real.log (max T 1)
  have hκ0 : 0 ≤ κ := Real.log_nonneg (le_max_right _ _)
  have hlogT : Real.log T ≤ κ :=
    Real.log_le_log hTpos (le_max_left _ _)
  have hC0 : 0 ≤ Real.sqrt 2 * Real.sqrt T * (2 * κ + 7) := by
    apply mul_nonneg (by positivity)
    linarith
  refine ⟨Real.sqrt 2 * Real.sqrt T * (2 * κ + 7), hC0, ?_⟩
  intro d hd hd1 L hL hLT K
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hlognonneg : 0 ≤ Real.log (1 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd]
    linarith
  have hL0 : 0 ≤ L := hL.le
  have hlogL : Real.log L ≤ κ := le_trans (Real.log_le_log hL hLT) hlogT
  have hlogLd : Real.log (L / d) = Real.log L + Real.log (1 / d) := by
    have h1 : Real.log (1 / d) = -Real.log d := by
      rw [Real.log_div one_ne_zero hd.ne', Real.log_one]
      ring
    rw [Real.log_div hL.ne' hd.ne', h1]
    ring
  have hlogLd_le : Real.log (L / d) ≤ κ + Real.log (1 / d) := by
    rw [hlogLd]
    linarith
  let x : ℝ := Real.log (L / d) / Real.log 2
  have hx_le : x ≤ 2 * (κ + Real.log (1 / d)) := by
    simp only [x]
    have hℓκ : 0 ≤ κ + Real.log (1 / d) := by linarith
    calc Real.log (L / d) / Real.log 2
        ≤ (κ + Real.log (1 / d)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogLd_le hlog2pos.le
      _ ≤ (κ + Real.log (1 / d)) / (1 / 2) :=
          div_le_div_of_nonneg_left hℓκ (by norm_num) hlog2half
      _ = 2 * (κ + Real.log (1 / d)) := by ring
  let J : ℕ := ⌊max x 0⌋₊ + 1
  have hJle : (J : ℝ) ≤ 2 * (κ + Real.log (1 / d)) + 2 := by
    have hfl : (⌊max x 0⌋₊ : ℝ) ≤ max x 0 := Nat.floor_le (le_max_right _ _)
    have hmaxle : max x 0 ≤ 2 * (κ + Real.log (1 / d)) :=
      max_le hx_le (by linarith)
    have hJeq : (J : ℝ) = (⌊max x 0⌋₊ : ℝ) + 1 := by
      simp [J]
    rw [hJeq]
    linarith
  have hpowJ : L / d ≤ (2 : ℝ) ^ J := by
    have hxlt : x < (J : ℝ) := by
      have h1 : x ≤ max x 0 := le_max_left _ _
      have h2 : max x 0 < (⌊max x 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((⌊max x 0⌋₊ : ℝ) + 1) = (J : ℝ) := by simp [J]
      linarith
    have hlog_lt : Real.log (L / d) < Real.log ((2 : ℝ) ^ J) := by
      rw [Real.log_pow]
      have hxmul : x * Real.log 2 = Real.log (L / d) := by
        simp only [x]
        field_simp [hlog2pos.ne']
      rw [← hxmul]
      exact mul_lt_mul_of_pos_right hxlt hlog2pos
    exact le_of_lt ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt)
  have htailLen : ∀ n : ℕ, J ≤ n → dyadLen L n ≤ d := by
    intro n hn
    have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h2n : 0 < (2 : ℝ) ^ n := by positivity
    have hLdpos : 0 < L / d := div_pos hL hd
    have hle : L / (2 : ℝ) ^ n ≤ L / (L / d) :=
      div_le_div_of_nonneg_left hL0 hLdpos (le_trans hpowJ hpow)
    have heq : L / (L / d) = d := by field_simp
    rw [dyadLen]
    linarith
  let B : ℝ := Real.sqrt (2 * T)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq45 : q ≤ 4 / 5 := sqrt_two_inv_le_four_fifths
  let c : ℝ := Real.sqrt 2 * L / Real.sqrt d
  have hc0 : 0 ≤ c := by positivity
  have hcqB : c * q ^ J ≤ B := by
    have hsqrtpowJ : Real.sqrt ((2 : ℝ) ^ J) = (Real.sqrt 2) ^ J := sqrt_pow_two J
    have hqJ : q ^ J = (Real.sqrt ((2 : ℝ) ^ J))⁻¹ := by
      rw [hsqrtpowJ, ← inv_pow]
    have hsqrtJpos : 0 < Real.sqrt ((2 : ℝ) ^ J) := Real.sqrt_pos.mpr (by positivity)
    have hsqrtLdpos : 0 < Real.sqrt (L / d) := Real.sqrt_pos.mpr (by positivity)
    have hsqrtLe : Real.sqrt (L / d) ≤ Real.sqrt ((2 : ℝ) ^ J) :=
      Real.sqrt_le_sqrt hpowJ
    have hqJle : q ^ J ≤ (Real.sqrt (L / d))⁻¹ := by
      rw [hqJ, ← one_div, ← one_div, div_le_div_iff₀ hsqrtJpos hsqrtLdpos]
      nlinarith [hsqrtJpos, hsqrtLdpos, hsqrtLe]
    have hsqrtLd_eq : Real.sqrt (L / d) = Real.sqrt L / Real.sqrt d :=
      Real.sqrt_div hL0 d
    have hsqrtLpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    calc c * q ^ J
        ≤ c * (Real.sqrt (L / d))⁻¹ := mul_le_mul_of_nonneg_left hqJle hc0
      _ = Real.sqrt 2 * Real.sqrt L := by
          simp only [c]
          rw [hsqrtLd_eq, inv_div]
          field_simp [hsqd.ne', hsqrtLpos.ne']
          rw [Real.sq_sqrt hL0]
      _ = Real.sqrt (2 * L) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ B := by
          apply Real.sqrt_le_sqrt
          nlinarith
  have hterm : ∀ n : ℕ,
      Real.sqrt (2 * (2 : ℝ) ^ n) *
          min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d) ≤
        if n < J then B else B * q ^ (n - J) := by
    intro n
    split_ifs with hn
    · have hpowpos : 0 < (2 : ℝ) ^ n := by positivity
      have hmin : min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d) ≤
          Real.sqrt (dyadLen L n) := min_le_left _ _
      calc Real.sqrt (2 * (2 : ℝ) ^ n) *
              min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)
          ≤ Real.sqrt (2 * (2 : ℝ) ^ n) * Real.sqrt (dyadLen L n) :=
            mul_le_mul_of_nonneg_left hmin (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * L) := by
            rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ n)]
            congr 1
            simp only [dyadLen]
            field_simp [hpowpos.ne']
        _ ≤ B := by
            apply Real.sqrt_le_sqrt
            nlinarith
    · push_neg at hn
      have hmin : min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d) ≤
          dyadLen L n / Real.sqrt d := min_le_right _ _
      have hpow : Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n = q ^ n := by
        rw [sqrt_pow_two n, ← div_pow]
        congr 1
        simp only [q]
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [← one_div]
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
      calc Real.sqrt (2 * (2 : ℝ) ^ n) *
              min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)
          ≤ Real.sqrt (2 * (2 : ℝ) ^ n) * (dyadLen L n / Real.sqrt d) :=
            mul_le_mul_of_nonneg_left hmin (Real.sqrt_nonneg _)
        _ = c * q ^ n := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            simp only [dyadLen]
            have hsplit : Real.sqrt ((2 : ℝ) ^ n) * (L / (2 : ℝ) ^ n / Real.sqrt d)
                = (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) * (L / Real.sqrt d) := by
              field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ n).ne']
            rw [mul_assoc, hsplit, hpow]
            simp only [c]
            ring
        _ = c * q ^ J * q ^ (n - J) := by
            rw [mul_assoc, ← pow_add, show J + (n - J) = n by omega]
        _ ≤ B * q ^ (n - J) := by
            exact mul_le_mul_of_nonneg_right hcqB (pow_nonneg hq0 _)
  have hsum : (∑ n ∈ Finset.range K,
      Real.sqrt (2 * (2 : ℝ) ^ n) *
        min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)) ≤
      B * ((J : ℝ) + 5) := by
    calc (∑ n ∈ Finset.range K,
        Real.sqrt (2 * (2 : ℝ) ^ n) *
          min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d))
        ≤ ∑ n ∈ Finset.range K, (if n < J then B else B * q ^ (n - J)) :=
          Finset.sum_le_sum (fun n _ => hterm n)
      _ ≤ B * ((J : ℝ) + 5) := by
          rcases le_total K J with hKJ | hJK
          · have h1 : (∑ n ∈ Finset.range K,
                (if n < J then B else B * q ^ (n - J))) =
                ∑ _n ∈ Finset.range K, B := by
              apply Finset.sum_congr rfl
              intro n hn
              rw [if_pos (lt_of_lt_of_le (Finset.mem_range.mp hn) hKJ)]
            rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hKle : (K : ℝ) ≤ J := by exact_mod_cast hKJ
            have : (K : ℝ) * B ≤ (J : ℝ) * B := mul_le_mul_of_nonneg_right hKle hB0
            nlinarith
          · have hKsplit : K = J + (K - J) := by omega
            rw [hKsplit, Finset.sum_range_add]
            have hfirst : (∑ n ∈ Finset.range J,
                (if n < J then B else B * q ^ (n - J))) = (J : ℝ) * B := by
              have : (∑ n ∈ Finset.range J,
                  (if n < J then B else B * q ^ (n - J))) =
                  ∑ _n ∈ Finset.range J, B := by
                apply Finset.sum_congr rfl
                intro n hn
                rw [if_pos (Finset.mem_range.mp hn)]
              rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hsecond : (∑ m ∈ Finset.range (K - J),
                (if J + m < J then B else B * q ^ (J + m - J))) ≤ B * 5 := by
              have hcongr : ∀ m : ℕ,
                  (if J + m < J then B else B * q ^ (J + m - J)) = B * q ^ m := by
                intro m
                have hnot : ¬ (J + m < J) := by omega
                rw [if_neg hnot]
                congr 2
                omega
              have : (∑ m ∈ Finset.range (K - J),
                  (if J + m < J then B else B * q ^ (J + m - J))) =
                  ∑ m ∈ Finset.range (K - J), B * q ^ m := by
                apply Finset.sum_congr rfl
                intro m _
                exact hcongr m
              rw [this, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (geom_sum_le_five hq0 hq45 (K - J)) hB0
            rw [hfirst]
            nlinarith
  have hB_eq : B = Real.sqrt 2 * Real.sqrt T := by
    simp only [B]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc (∑ n ∈ Finset.range K,
        Real.sqrt (2 * (2 : ℝ) ^ n) *
          min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d))
      ≤ B * ((J : ℝ) + 5) := hsum
    _ ≤ B * (2 * (κ + Real.log (1 / d)) + 7) := by
        apply mul_le_mul_of_nonneg_left _ hB0
        linarith
    _ ≤ (Real.sqrt 2 * Real.sqrt T * (2 * κ + 7)) * (1 + Real.log (1 / d)) := by
        rw [hB_eq]
        have hcoef : 2 * (κ + Real.log (1 / d)) + 7 ≤
            (2 * κ + 7) * (1 + Real.log (1 / d)) := by
          nlinarith [hκ0, hlognonneg]
        have hmul := mul_le_mul_of_nonneg_left hcoef
          (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * Real.sqrt T)
        calc Real.sqrt 2 * Real.sqrt T * (2 * (κ + Real.log (1 / d)) + 7)
            ≤ Real.sqrt 2 * Real.sqrt T * ((2 * κ + 7) * (1 + Real.log (1 / d))) := hmul
          _ = (Real.sqrt 2 * Real.sqrt T * (2 * κ + 7)) * (1 + Real.log (1 / d)) := by ring

end RieszChaos.ProofsB.E4Disc
