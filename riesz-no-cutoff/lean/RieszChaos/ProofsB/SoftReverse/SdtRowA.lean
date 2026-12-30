module

public import RieszChaos.ProofsB.SoftReverse.SdtAbs

/-! # Dyadic scale lemmas for the one-time row bounds (prefix `sdt_`)

Geometric sums over the dyadic scales `2^k d`, the choice of the number of scales `K` with
`1 ≤ 2^K d ≤ 2`, and the pointwise dyadic domination of the envelope `E_p`. -/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal
open RieszChaos

namespace RieszChaos.ProofsB

/-- Geometric sum of `(2^k d)^e` for `e > 0`, bounded by the top term. -/
lemma sdt_geom_sum_rpow {e : ℝ} (he : 0 < e) {d : ℝ} (hd : 0 < d) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((2:ℝ) ^ k * d) ^ e ≤ ((2:ℝ) ^ e / ((2:ℝ) ^ e - 1)) * ((2:ℝ) ^ K * d) ^ e := by
  have ht : 1 < (2:ℝ) ^ e := Real.one_lt_rpow (by norm_num) he
  have hc : ((2:ℝ) ^ e / ((2:ℝ) ^ e - 1)) * ((2:ℝ) ^ e - 1) = (2:ℝ) ^ e :=
    div_mul_cancel₀ _ (by linarith)
  have hc0 : 0 ≤ (2:ℝ) ^ e / ((2:ℝ) ^ e - 1) := div_nonneg (by linarith) (by linarith)
  induction K with
  | zero =>
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg hc0 (Real.rpow_nonneg hd.le _)
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hu : ((2:ℝ) ^ (K + 1) * d) ^ e = (2:ℝ) ^ e * ((2:ℝ) ^ K * d) ^ e := by
      have h2 : (2:ℝ) ^ (K + 1) * d = 2 * ((2:ℝ) ^ K * d) := by ring
      rw [h2, Real.mul_rpow (by norm_num) (by positivity)]
    rw [hu]
    have hnn : 0 ≤ ((2:ℝ) ^ K * d) ^ e := Real.rpow_nonneg (by positivity) _
    have key : ((2:ℝ) ^ e / ((2:ℝ) ^ e - 1)) * ((2:ℝ) ^ e * ((2:ℝ) ^ K * d) ^ e) -
        (((2:ℝ) ^ e / ((2:ℝ) ^ e - 1)) * ((2:ℝ) ^ K * d) ^ e + ((2:ℝ) ^ K * d) ^ e) =
        ((2:ℝ) ^ K * d) ^ e * ((2:ℝ) ^ e - 1) := by
      linear_combination (((2:ℝ) ^ K * d) ^ e) * hc
    have hpos : 0 ≤ ((2:ℝ) ^ K * d) ^ e * ((2:ℝ) ^ e - 1) :=
      mul_nonneg hnn (by linarith)
    linarith [ih]

/-- Choice of the number of dyadic scales: `1 ≤ 2^K d ≤ 2` and `K ≤ 2 log(1/d) + 1`. -/
lemma sdt_scale_exists {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ K : ℕ, 1 ≤ (2:ℝ) ^ K * d ∧ (2:ℝ) ^ K * d ≤ 2 ∧ (K:ℝ) ≤ 2 * Real.log (1 / d) + 1 := by
  have hx : (1:ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  refine ⟨n + 1, ?_, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_right hn2 hd
    rw [one_div, inv_mul_cancel₀ hd.ne'] at h
    linarith
  · have h := mul_le_mul_of_nonneg_right hn1 hd.le
    rw [one_div, inv_mul_cancel₀ hd.ne'] at h
    have e : (2:ℝ) ^ (n + 1) * d = 2 * ((2:ℝ) ^ n * d) := by ring
    rw [e]
    linarith
  · have hl := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ) ^ n) hn1
    rw [Real.log_pow] at hl
    have hL2 := Real.log_two_gt_d9
    have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg hx
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hn : (n:ℝ) ≤ 2 * Real.log (1 / d) := by
      nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hL2.le)]
    push_cast
    linarith

/-- Pointwise dyadic domination of `E_p` with `p ≥ 0` when `1 ≤ 2^K d`. -/
lemma sdt_scale_pointwise {p : ℝ} (hp : 0 ≤ p) {d : ℝ} (hd : 0 < d) (K : ℕ)
    (hK : 1 ≤ (2:ℝ) ^ K * d) (x : Pos) :
    ENNReal.ofReal (sdyE p d x) ≤ 1 + ∑ k ∈ Finset.range K,
      (if ‖x‖ ≤ (2:ℝ) ^ (k + 1) * d then ENNReal.ofReal (((2:ℝ) ^ k * d) ^ (-p)) else 0) := by
  have hm0 : 0 < max ‖x‖ d := lt_max_of_lt_right hd
  have hE : sdyE p d x = (max ‖x‖ d) ^ (-p) := rfl
  by_cases h1 : 1 ≤ max ‖x‖ d
  · have hle : (max ‖x‖ d) ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    calc ENNReal.ofReal (sdyE p d x) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (by rw [hE]; exact hle)
      _ = 1 := ENNReal.ofReal_one
      _ ≤ 1 + ∑ k ∈ Finset.range K,
          (if ‖x‖ ≤ (2:ℝ) ^ (k + 1) * d then ENNReal.ofReal (((2:ℝ) ^ k * d) ^ (-p)) else 0) :=
          le_self_add
  · push Not at h1
    have hx : (1:ℝ) ≤ max ‖x‖ d / d := by
      rw [le_div_iff₀ hd]; linarith [le_max_right ‖x‖ d]
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
    have hn1' : (2:ℝ) ^ n * d ≤ max ‖x‖ d := (le_div_iff₀ hd).mp hn1
    have hn2' : max ‖x‖ d < (2:ℝ) ^ (n + 1) * d := (div_lt_iff₀ hd).mp hn2
    have hnK : n < K := by
      by_contra hc
      push Not at hc
      have h3 : (2:ℝ) ^ K ≤ (2:ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hc
      have h4 : (2:ℝ) ^ K * d ≤ (2:ℝ) ^ n * d := mul_le_mul_of_nonneg_right h3 hd.le
      linarith
    have hcond : ‖x‖ ≤ (2:ℝ) ^ (n + 1) * d := le_trans (le_max_left _ _) hn2'.le
    have hpow : (max ‖x‖ d) ^ (-p) ≤ ((2:ℝ) ^ n * d) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hn1' (by linarith)
    let f : ℕ → ℝ≥0∞ := fun k =>
      (if ‖x‖ ≤ (2:ℝ) ^ (k + 1) * d then ENNReal.ofReal (((2:ℝ) ^ k * d) ^ (-p)) else 0)
    have hsingle : f n ≤ ∑ k ∈ Finset.range K, f k :=
      Finset.single_le_sum (f := f) (fun k _ => zero_le) (Finset.mem_range.mpr hnK)
    calc ENNReal.ofReal (sdyE p d x) ≤ ENNReal.ofReal (((2:ℝ) ^ n * d) ^ (-p)) :=
          ENNReal.ofReal_le_ofReal (by rw [hE]; exact hpow)
      _ = f n := by simp only [f, if_pos hcond]
      _ ≤ ∑ k ∈ Finset.range K, f k := hsingle
      _ ≤ 1 + ∑ k ∈ Finset.range K, f k := le_add_self

end RieszChaos.ProofsB
