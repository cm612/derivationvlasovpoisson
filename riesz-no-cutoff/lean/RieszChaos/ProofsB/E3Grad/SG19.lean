module

public import RieszChaos.ProofsB.E3Grad.SG18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma one_add_log_inv_le_three_inv_sqrt {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    1 + Real.log (1 / d) ≤ 3 / Real.sqrt d := by
  have hd1le : d ≤ 1 := le_of_lt hd1
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsqrt_le : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr hd1le
  have hd_eq : d = (Real.sqrt d) ^ 2 := (Real.sq_sqrt hd0.le).symm
  have h1d : (1 : ℝ) / d = (1 / Real.sqrt d) ^ 2 := by
    have hRHS : (1 / Real.sqrt d) ^ 2 = ((Real.sqrt d) ^ 2)⁻¹ := by
      rw [one_div, inv_pow]
    rw [hRHS]
    conv_lhs => rw [show d = (Real.sqrt d) ^ 2 from hd_eq]
    rw [one_div]
  have hlog_eq : Real.log (1 / d) = 2 * Real.log (1 / Real.sqrt d) := by
    rw [h1d, Real.log_pow]
    norm_num
  have hlog_le : Real.log (1 / Real.sqrt d) ≤ 1 / Real.sqrt d := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / Real.sqrt d by positivity)
    have : (1 / Real.sqrt d : ℝ) - 1 ≤ 1 / Real.sqrt d := by linarith
    exact h.trans this
  have hlogd_le : Real.log (1 / d) ≤ 2 * (1 / Real.sqrt d) := by
    rw [hlog_eq]
    nlinarith
  have h1le : (1 : ℝ) ≤ 1 / Real.sqrt d := by
    rw [le_div_iff₀ hsqrt_pos]
    linarith
  have hsum : 1 + Real.log (1 / d) ≤ 1 + 2 * (1 / Real.sqrt d) := by linarith
  have hRHS : 1 + 2 * (1 / Real.sqrt d) ≤ 3 / Real.sqrt d := by
    rw [show (3 : ℝ) / Real.sqrt d = 3 * (1 / Real.sqrt d) by ring]
    nlinarith
  exact hsum.trans hRHS

set_option maxHeartbeats 790000 in
lemma row_forcing_bound {T0 d δ : ℝ} (hT0 : 0 < T0)
    (hd0 : 0 < d) (hd1 : d < 1) (hδ0 : 0 ≤ δ) (hδT : δ ≤ T0) :
    (1 + Real.log (1 / d)) *
        (∫ v in (0 : ℝ)..δ,
          min (Real.sqrt (v * (1 + Real.log (1 / d)))) (v / Real.sqrt d)) ≤
      6 * (1 + T0) * (1 / d) * min (Real.sqrt δ) (δ / Real.sqrt d) := by
  set ℓ : ℝ := 1 + Real.log (1 / d) with hℓdef
  have hlog0 : 0 ≤ Real.log (1 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd0]
    linarith
  have hℓ0 : 0 ≤ ℓ := by dsimp [ℓ]; linarith
  have hℓle : ℓ ≤ 3 / Real.sqrt d := one_add_log_inv_le_three_inv_sqrt hd0 hd1
  -- integral bound by rectangle height
  have hpoint : ∀ v ∈ Set.Icc (0 : ℝ) δ,
      min (Real.sqrt (v * ℓ)) (v / Real.sqrt d) ≤ Real.sqrt (δ * ℓ) := by
    intro v hv
    refine (min_le_left _ _).trans ?_
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_right hv.2 hℓ0
  have hcont : ContinuousOn (fun v : ℝ =>
      min (Real.sqrt (v * ℓ)) (v / Real.sqrt d)) (Set.Icc (0 : ℝ) δ) := by
    have hs : Continuous (fun v : ℝ => Real.sqrt (v * ℓ)) :=
      Real.continuous_sqrt.comp (continuous_id.mul continuous_const)
    have hl : Continuous (fun v : ℝ => v / Real.sqrt d) :=
      continuous_id.div_const _
    exact (hs.min hl).continuousOn
  have hint : IntervalIntegrable (fun v : ℝ =>
      min (Real.sqrt (v * ℓ)) (v / Real.sqrt d)) volume 0 δ := by
    have hcont' : ContinuousOn (fun v : ℝ =>
        min (Real.sqrt (v * ℓ)) (v / Real.sqrt d)) (Set.uIcc (0 : ℝ) δ) := by
      rwa [Set.uIcc_of_le hδ0]
    exact hcont'.intervalIntegrable
  have hconstInt : IntervalIntegrable (fun _ : ℝ => Real.sqrt (δ * ℓ)) volume 0 δ :=
    intervalIntegrable_const
  have hint_le : (∫ v in (0 : ℝ)..δ,
      min (Real.sqrt (v * ℓ)) (v / Real.sqrt d)) ≤ δ * Real.sqrt (δ * ℓ) := by
    have hmono := intervalIntegral.integral_mono_on hδ0 hint hconstInt hpoint
    calc (∫ v in (0 : ℝ)..δ,
          min (Real.sqrt (v * ℓ)) (v / Real.sqrt d))
        ≤ ∫ _v in (0 : ℝ)..δ, Real.sqrt (δ * ℓ) := hmono
      _ = δ * Real.sqrt (δ * ℓ) := by
          rw [intervalIntegral.integral_const]
          simp [smul_eq_mul]
  -- algebra with q = d^{1/4}
  set q : ℝ := Real.sqrt (Real.sqrt d) with hqdef
  have hqpos : 0 < q := by
    dsimp [q]
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hd0)
  have hq1 : q ≤ 1 := by
    dsimp [q]
    exact Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr (le_of_lt hd1))
  have hq2 : q ^ 2 = Real.sqrt d := by
    dsimp [q]
    rw [Real.sq_sqrt (Real.sqrt_nonneg d)]
  have hq4 : q ^ 4 = d := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt d) ^ 2 := by rw [hq2]
      _ = d := Real.sq_sqrt hd0.le
  have hℓ_sqrt_le : Real.sqrt ℓ ≤ Real.sqrt 3 / q := by
    have h1 : Real.sqrt ℓ ≤ Real.sqrt (3 / q ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      simpa [hq2] using hℓle
    have h2 : Real.sqrt (3 / q ^ 2) = Real.sqrt 3 / q := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hqpos.le]
    rwa [h2] at h1
  have hℓsqrt_le : ℓ * Real.sqrt ℓ ≤ 3 * Real.sqrt 3 / q ^ 3 := by
    have hmul := mul_le_mul hℓle hℓ_sqrt_le (Real.sqrt_nonneg ℓ) (by positivity)
    have hℓle' : ℓ ≤ 3 / q ^ 2 := by simpa [hq2] using hℓle
    calc ℓ * Real.sqrt ℓ ≤ (3 / q ^ 2) * (Real.sqrt 3 / q) :=
          mul_le_mul hℓle' hℓ_sqrt_le (Real.sqrt_nonneg ℓ) (by positivity)
      _ = 3 * Real.sqrt 3 / q ^ 3 := by field_simp [hqpos.ne']
  have hsqrtδ_le : Real.sqrt δ ≤ 1 + T0 := by
    have h1 : Real.sqrt δ ≤ Real.sqrt T0 := Real.sqrt_le_sqrt hδT
    have h2 : Real.sqrt T0 ≤ 1 + T0 := by
      have h3 : 0 ≤ Real.sqrt T0 := Real.sqrt_nonneg T0
      nlinarith [hT0, Real.sq_sqrt hT0.le]
    exact h1.trans h2
  have hmain_le : ℓ * (∫ v in (0 : ℝ)..δ,
      min (Real.sqrt (v * ℓ)) (v / Real.sqrt d)) ≤
      3 * Real.sqrt 3 / q ^ 3 * (δ * Real.sqrt δ) := by
    have hmul : ℓ * (∫ v in (0 : ℝ)..δ,
        min (Real.sqrt (v * ℓ)) (v / Real.sqrt d)) ≤
        ℓ * (δ * Real.sqrt (δ * ℓ)) :=
      mul_le_mul_of_nonneg_left hint_le hℓ0
    have hspl : Real.sqrt (δ * ℓ) = Real.sqrt δ * Real.sqrt ℓ :=
      Real.sqrt_mul hδ0 ℓ
    calc ℓ * (∫ v in (0 : ℝ)..δ,
          min (Real.sqrt (v * ℓ)) (v / Real.sqrt d))
        ≤ ℓ * (δ * Real.sqrt (δ * ℓ)) := hmul
      _ = δ * Real.sqrt δ * (ℓ * Real.sqrt ℓ) := by
          rw [hspl]; ring
      _ ≤ δ * Real.sqrt δ * (3 * Real.sqrt 3 / q ^ 3) := by
          refine mul_le_mul_of_nonneg_left hℓsqrt_le ?_
          exact mul_nonneg hδ0 (Real.sqrt_nonneg δ)
      _ = 3 * Real.sqrt 3 / q ^ 3 * (δ * Real.sqrt δ) := by ring
  have h3sqrt3_le : 3 * Real.sqrt 3 ≤ 6 := by
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    nlinarith
  by_cases hcase : δ ≤ d
  · have hmin : min (Real.sqrt δ) (δ / Real.sqrt d) = δ / Real.sqrt d :=
      min_eq_right (div_sqrt_le_sqrt_of_le hd0 hδ0 hcase)
    rw [hmin]
    have hsqrtδ_le_q2 : Real.sqrt δ ≤ q ^ 2 := by
      rw [hq2]
      exact Real.sqrt_le_sqrt hcase
    have hstep : 3 * Real.sqrt 3 / q ^ 3 * (δ * Real.sqrt δ) ≤
        3 * Real.sqrt 3 / q ^ 3 * (δ * q ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hsqrtδ_le_q2 hδ0
    have hstep2 : 3 * Real.sqrt 3 / q ^ 3 * (δ * q ^ 2) = 3 * Real.sqrt 3 * δ / q := by
      field_simp [hqpos.ne']
    have htarget : 6 * (1 + T0) * (1 / d) * (δ / Real.sqrt d) =
        6 * (1 + T0) * (δ / q ^ 6) := by
      rw [show Real.sqrt d = q ^ 2 from hq2.symm]
      rw [show d = q ^ 4 from hq4.symm]
      field_simp [hqpos.ne']
    rw [htarget]
    have hq5le : q ^ 5 ≤ 1 := by
      calc q ^ 5 ≤ 1 ^ 5 := pow_le_pow_left₀ hqpos.le hq1 5
        _ = 1 := by norm_num
    have hcoef : 3 * Real.sqrt 3 * δ / q ≤ 6 * (1 + T0) * (δ / q ^ 6) := by
      have hq6pos : 0 < q ^ 6 := by positivity
      have hleft : 3 * Real.sqrt 3 * δ * q ^ 5 ≤ 6 * (1 + T0) * δ := by
        have h1 : 3 * Real.sqrt 3 * δ * q ^ 5 ≤ 3 * Real.sqrt 3 * δ := by
          have hnn : 0 ≤ 3 * Real.sqrt 3 * δ := by positivity
          nlinarith [hq5le, hnn, mul_nonneg hnn (by linarith : 0 ≤ 1 - q ^ 5)]
        have h2 : 3 * Real.sqrt 3 * δ ≤ 6 * (1 + T0) * δ := by
          have hbase : 3 * Real.sqrt 3 ≤ 6 * (1 + T0) := by nlinarith [hT0]
          exact mul_le_mul_of_nonneg_right hbase hδ0
        exact h1.trans h2
      calc 3 * Real.sqrt 3 * δ / q
          = (3 * Real.sqrt 3 * δ * q ^ 5) / q ^ 6 := by
              field_simp [hqpos.ne']
          _ ≤ (6 * (1 + T0) * δ) / q ^ 6 :=
              div_le_div_of_nonneg_right hleft hq6pos.le
          _ = 6 * (1 + T0) * (δ / q ^ 6) := by ring
    calc ℓ * (∫ v in (0 : ℝ)..δ,
          min (Real.sqrt (v * ℓ)) (v / Real.sqrt d))
        ≤ 3 * Real.sqrt 3 / q ^ 3 * (δ * Real.sqrt δ) := hmain_le
      _ ≤ 3 * Real.sqrt 3 / q ^ 3 * (δ * q ^ 2) := hstep
      _ = 3 * Real.sqrt 3 * δ / q := hstep2
      _ ≤ 6 * (1 + T0) * (δ / q ^ 6) := hcoef
  · have hdlt : d < δ := lt_of_not_ge hcase
    have hmin : min (Real.sqrt δ) (δ / Real.sqrt d) = Real.sqrt δ :=
      min_eq_left (sqrt_le_div_sqrt_of_le hd0 hδ0 hdlt.le)
    rw [hmin]
    have htarget : 6 * (1 + T0) * (1 / d) * Real.sqrt δ =
        6 * (1 + T0) * (Real.sqrt δ / q ^ 4) := by
      rw [show d = q ^ 4 from hq4.symm]
      field_simp [hqpos.ne']
    rw [htarget]
    have hstep : 3 * Real.sqrt 3 / q ^ 3 * (δ * Real.sqrt δ) ≤
        6 * (1 + T0) * (Real.sqrt δ / q ^ 4) := by
      have hnum : 3 * Real.sqrt 3 * δ * Real.sqrt δ * q ≤
          6 * (1 + T0) * Real.sqrt δ := by
        have hδq : δ * q ≤ T0 := by
          have h1 : δ * q ≤ T0 * 1 :=
            mul_le_mul hδT hq1 hqpos.le hT0.le
          simpa using h1
        have hnn : 0 ≤ 3 * Real.sqrt 3 * Real.sqrt δ := by positivity
        have h1 : 3 * Real.sqrt 3 * δ * Real.sqrt δ * q ≤
            3 * Real.sqrt 3 * T0 * Real.sqrt δ := by
          calc 3 * Real.sqrt 3 * δ * Real.sqrt δ * q
              = (3 * Real.sqrt 3 * Real.sqrt δ) * (δ * q) := by ring
            _ ≤ (3 * Real.sqrt 3 * Real.sqrt δ) * T0 :=
                mul_le_mul_of_nonneg_left hδq hnn
            _ = 3 * Real.sqrt 3 * T0 * Real.sqrt δ := by ring
        have hcoef : 3 * Real.sqrt 3 * T0 ≤ 6 * (1 + T0) := by
          have h1' : 3 * Real.sqrt 3 * T0 ≤ 6 * T0 :=
            mul_le_mul_of_nonneg_right h3sqrt3_le hT0.le
          nlinarith [hT0]
        have h2 : 3 * Real.sqrt 3 * T0 * Real.sqrt δ ≤
            6 * (1 + T0) * Real.sqrt δ := by
          exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg δ)
        exact h1.trans h2
      have hq3pos : 0 < q ^ 3 := by positivity
      have hq4pos : 0 < q ^ 4 := by positivity
      calc 3 * Real.sqrt 3 / q ^ 3 * (δ * Real.sqrt δ)
          = (3 * Real.sqrt 3 * δ * Real.sqrt δ * q) / q ^ 4 := by
              field_simp [hqpos.ne']
        _ ≤ (6 * (1 + T0) * Real.sqrt δ) / q ^ 4 :=
              div_le_div_of_nonneg_right hnum hq4pos.le
        _ = 6 * (1 + T0) * (Real.sqrt δ / q ^ 4) := by ring
    calc ℓ * (∫ v in (0 : ℝ)..δ,
          min (Real.sqrt (v * ℓ)) (v / Real.sqrt d))
        ≤ 3 * Real.sqrt 3 / q ^ 3 * (δ * Real.sqrt δ) := hmain_le
      _ ≤ 6 * (1 + T0) * (Real.sqrt δ / q ^ 4) := hstep
