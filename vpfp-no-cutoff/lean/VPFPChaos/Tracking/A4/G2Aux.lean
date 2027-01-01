module

public import VPFPChaos.Tracking.A4.A4Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# A4 support: elementary bounds for the `g₂` time-interpolation step

The `g₂` estimate in `eq:back` interpolates the two pointwise bounds on `G` with the
weighted `L²` energy.  The two branches are combined by `min(A,B) ≤ √(A B)`, giving a
single power `(t-s)^{1/(2q)}` whose time integral is bounded by `T^{3/2}` without any
logarithmic integral.  This file collects the elementary real and `ENNReal` bounds used
in that step.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- For `x ≥ 0` and `1 ≤ r`, `x^{1/r} ≤ x + 1`. -/
lemma trkA4_g2_rpow_inv_le_add_one {x : ℝ} (hx : 0 ≤ x) {r : ℝ} (hr : 1 ≤ r) :
    x ^ (1 / r) ≤ x + 1 := by
  have hexp_nn : 0 ≤ 1 / r := by positivity
  have hexp_le : 1 / r ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hr
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hle : x ^ (1 / r) ≤ (1 : ℝ) ^ (1 / r) :=
      Real.rpow_le_rpow hx hx1.le hexp_nn
    rw [Real.one_rpow] at hle
    linarith
  · have hle : x ^ (1 / r) ≤ x ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
    rw [Real.rpow_one] at hle
    linarith

/-- For `N ≥ 2` and `c ≥ 0`, `a^{-c/q} ≤ exp (c/3)`. -/
lemma trkA4_a_rpow_neg_const_div_q_le {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    (trkA4_a N) ^ (-(c) / (trkA4_q N : ℝ)) ≤ Real.exp (c / 3) := by
  have ha := trkA4_a_pos hN
  have hq := trkA4_q_pos hN
  have h3 := trkA4_a_rpow_neg_three_div_q_le hN
  have hrew : -(c) / (trkA4_q N : ℝ) =
      (-(3 : ℝ) / (trkA4_q N : ℝ)) * (c / 3) := by
    field_simp [hq.ne'] <;> ring
  rw [hrew, Real.rpow_mul ha.le]
  refine (Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) h3 (by positivity)).trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]

/-- `L^{1/q} ≤ e`. -/
lemma trkA4_L_rpow_inv_q_le {N : ℕ} (hN : 2 ≤ N) :
    (trkA4_L N) ^ (1 / (trkA4_q N : ℝ)) ≤ Real.exp 1 := by
  have hL : 1 < trkA4_L N := trkA4_L_gt_one hN
  have hLpos : 0 < trkA4_L N := by linarith
  have hq : trkA4_L N ≤ (trkA4_q N : ℝ) := by
    simpa [trkA4_q] using (Nat.le_ceil (trkA4_L N))
  have hlog_nn : 0 ≤ Real.log (trkA4_L N) := Real.log_nonneg hL.le
  have hinv_le : 1 / (trkA4_q N : ℝ) ≤ 1 / trkA4_L N :=
    one_div_le_one_div_of_le hLpos hq
  have hlog_le : Real.log (trkA4_L N) ≤ trkA4_L N := by
    have := Real.log_le_sub_one_of_pos hLpos
    linarith
  rw [Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  calc Real.log (trkA4_L N) * (1 / (trkA4_q N : ℝ))
      ≤ Real.log (trkA4_L N) * (1 / trkA4_L N) :=
        mul_le_mul_of_nonneg_left hinv_le hlog_nn
    _ = Real.log (trkA4_L N) / trkA4_L N := by ring
    _ ≤ 1 := by
        rw [div_le_one hLpos]
        exact hlog_le

/-- Algebra of the two pointwise gradient branches: the product of the two
`1/q`-powers is the expected monomial in `a`, `ν` and `√h`. -/
lemma trkA4_g2_factor_eq {C1 C2 a ν h q : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (ha : 0 < a) (hν : 0 < ν) (hh : 0 < h)
    (hq : 0 < q) :
    (C1 * a ^ (-(3 : ℝ)) * h) ^ (1 / q) *
        (C2 * ((a ^ 2)⁻¹ / Real.sqrt (ν * h))) ^ (1 / q) =
      (C1 * C2) ^ (1 / q) * a ^ (-(5 : ℝ) / q) *
        ν ^ (-(1 : ℝ) / (2 * q)) * (Real.sqrt h) ^ (1 / q) := by
  have hνh_nn : 0 ≤ ν * h := (mul_pos hν hh).le
  have hsq_nn : 0 ≤ Real.sqrt (ν * h) := Real.sqrt_nonneg _
  have ha2 : (a ^ 2)⁻¹ = a ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_natCast a 2]
    exact (Real.rpow_neg ha.le (2 : ℝ)).symm
  have hA : (C1 * a ^ (-(3 : ℝ)) * h) ^ (1 / q) =
      C1 ^ (1 / q) * a ^ (-(3 : ℝ) / q) * h ^ (1 / q) := by
    rw [show C1 * a ^ (-(3 : ℝ)) * h = (C1 * a ^ (-(3 : ℝ))) * h by ring,
      Real.mul_rpow (mul_nonneg hC1 (Real.rpow_nonneg ha.le _)) hh.le,
      Real.mul_rpow hC1 (Real.rpow_nonneg ha.le _)]
    rw [← Real.rpow_mul ha.le (-(3 : ℝ)) (1 / q)]
    congr 2
    ring
  have hB : (C2 * ((a ^ 2)⁻¹ / Real.sqrt (ν * h))) ^ (1 / q) =
      C2 ^ (1 / q) * a ^ (-(2 : ℝ) / q) *
        (Real.sqrt (ν * h)) ^ (-(1 : ℝ) / q) := by
    have hsqrtinv : (Real.sqrt (ν * h))⁻¹ = (Real.sqrt (ν * h)) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hsq_nn, Real.rpow_one]
    rw [ha2, div_eq_mul_inv, hsqrtinv]
    have hinner_nn : 0 ≤ a ^ (-(2 : ℝ)) * (Real.sqrt (ν * h)) ^ (-(1 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hsq_nn _)
    calc (C2 * (a ^ (-(2 : ℝ)) * (Real.sqrt (ν * h)) ^ (-(1 : ℝ)))) ^ (1 / q)
        = C2 ^ (1 / q) *
            (a ^ (-(2 : ℝ)) * (Real.sqrt (ν * h)) ^ (-(1 : ℝ))) ^ (1 / q) :=
          Real.mul_rpow hC2 hinner_nn
      _ = C2 ^ (1 / q) *
            ((a ^ (-(2 : ℝ))) ^ (1 / q) *
              ((Real.sqrt (ν * h)) ^ (-(1 : ℝ))) ^ (1 / q)) := by
          rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hsq_nn _)]
      _ = C2 ^ (1 / q) *
            (a ^ (-(2 : ℝ) * (1 / q)) *
              (Real.sqrt (ν * h)) ^ (-(1 : ℝ) * (1 / q))) := by
          rw [← Real.rpow_mul ha.le (-(2 : ℝ)) (1 / q),
            ← Real.rpow_mul hsq_nn (-(1 : ℝ)) (1 / q)]
      _ = C2 ^ (1 / q) * a ^ (-(2 : ℝ) / q) *
            (Real.sqrt (ν * h)) ^ (-(1 : ℝ) / q) := by
          rw [show -(2 : ℝ) * (1 / q) = -(2 : ℝ) / q by ring,
            show -(1 : ℝ) * (1 / q) = -(1 : ℝ) / q by ring]
          ring
  have hsqrt : (Real.sqrt (ν * h)) ^ (-(1 : ℝ) / q) =
      ν ^ (-(1 : ℝ) / (2 * q)) * h ^ (-(1 : ℝ) / (2 * q)) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hνh_nn (1 / 2) (-(1 : ℝ) / q)]
    have hexp : (1 / 2 : ℝ) * (-(1 : ℝ) / q) = -(1 : ℝ) / (2 * q) := by
      field_simp [hq.ne'] <;> ring
    rw [hexp]
    exact Real.mul_rpow hν.le hh.le
  have hcombine_h : h ^ (1 / q) * h ^ (-(1 : ℝ) / (2 * q)) =
      (Real.sqrt h) ^ (1 / q) := by
    rw [← Real.rpow_add hh (1 / q) (-(1 : ℝ) / (2 * q))]
    have hexp : 1 / q + (-(1 : ℝ) / (2 * q)) = 1 / (2 * q) := by
      field_simp [hq.ne'] <;> ring
    rw [hexp, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le (1 / 2) (1 / q)]
    congr 1
    field_simp [hq.ne'] <;> ring
  rw [hA, hB, hsqrt]
  calc C1 ^ (1 / q) * a ^ (-(3 : ℝ) / q) * h ^ (1 / q) *
        (C2 ^ (1 / q) * a ^ (-(2 : ℝ) / q) *
          (ν ^ (-(1 : ℝ) / (2 * q)) * h ^ (-(1 : ℝ) / (2 * q))))
      = (C1 ^ (1 / q) * (C2 ^ (1 / q) * (a ^ (-(3 : ℝ) / q) * a ^ (-(2 : ℝ) / q)))) *
          (h ^ (1 / q) * h ^ (-(1 : ℝ) / (2 * q))) * ν ^ (-(1 : ℝ) / (2 * q)) := by
        ring
    _ = (C1 ^ (1 / q) * (C2 ^ (1 / q) * a ^ (-(5 : ℝ) / q))) *
          (Real.sqrt h) ^ (1 / q) * ν ^ (-(1 : ℝ) / (2 * q)) := by
        rw [hcombine_h]
        have hadd : a ^ (-(3 : ℝ) / q) * a ^ (-(2 : ℝ) / q) = a ^ (-(5 : ℝ) / q) := by
          rw [← Real.rpow_add ha]
          congr 1
          field_simp [hq.ne'] <;> ring
        rw [hadd]
      _ = (C1 * C2) ^ (1 / q) * a ^ (-(5 : ℝ) / q) *
            ν ^ (-(1 : ℝ) / (2 * q)) * (Real.sqrt h) ^ (1 / q) := by
        rw [Real.mul_rpow hC1 hC2]
        ring

/-- Elementary AM–GM bound for the two pointwise gradients. -/
lemma trkA4_min_sq_rpow_le {C1 C2 a ν h p q : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (ha : 0 < a) (hν : 0 < ν) (hh : 0 ≤ h)
    (hp : 1 < p) (hq : 0 < q) (hsum : 1 / p + 1 / q = 1) :
    (min (C1 * a ^ (-(3 : ℝ)) * h)
        (C2 * ((a ^ 2)⁻¹ / Real.sqrt (ν * h)))) ^ (2 * (1 - 1 / p)) ≤
      (C1 * C2) ^ (1 / q) * a ^ (-(5 : ℝ) / q) *
        ν ^ (-(1 : ℝ) / (2 * q)) * (Real.sqrt h) ^ (1 / q) := by
  have hp_pos : 0 < p := by linarith
  have h1p : 1 / p = 1 - 1 / q := by linarith
  have hexp_eq : 2 * (1 - 1 / p) = 2 / q := by
    rw [h1p]; field_simp [hq.ne'] <;> ring
  by_cases hh0 : h = 0
  · subst h
    have hB0 : C2 * ((a ^ 2)⁻¹ / Real.sqrt (ν * 0)) = 0 := by simp
    have hA0 : C1 * a ^ (-(3 : ℝ)) * 0 = 0 := by ring
    rw [hA0, hB0]
    have hexp_pos : 0 < 2 * (1 - 1 / p) := by
      have hlt : 1 / p < 1 := by
        rw [div_lt_one hp_pos]; linarith
      nlinarith
    have hqinv_ne : (1 / q : ℝ) ≠ 0 := by positivity
    rw [min_self, Real.sqrt_zero, Real.zero_rpow hexp_pos.ne',
      Real.zero_rpow hqinv_ne, mul_zero]
  · have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
    let A : ℝ := C1 * a ^ (-(3 : ℝ)) * h
    let B : ℝ := C2 * ((a ^ 2)⁻¹ / Real.sqrt (ν * h))
    have hA_nn : 0 ≤ A := by
      dsimp [A]
      have h1 : 0 ≤ a ^ (-(3 : ℝ)) := Real.rpow_nonneg ha.le _
      positivity
    have hB_nn : 0 ≤ B := by
      dsimp [B]
      have h1 : 0 ≤ (a ^ 2)⁻¹ := by positivity
      have h2 : 0 ≤ Real.sqrt (ν * h) := Real.sqrt_nonneg _
      positivity
    have hmin_nn : 0 ≤ min A B := le_min hA_nn hB_nn
    have hmin_le_sqrt : min A B ≤ Real.sqrt (A * B) := by
      rw [Real.le_sqrt hmin_nn (mul_nonneg hA_nn hB_nn)]
      have h1 : min A B ≤ A := min_le_left A B
      have h2 : min A B ≤ B := min_le_right A B
      calc (min A B) ^ 2 = (min A B) * (min A B) := sq _
        _ ≤ A * B := mul_le_mul h1 h2 hmin_nn hA_nn
    have hexp_nn : 0 ≤ 2 * (1 - 1 / p) := by
      have : 1 / p ≤ 1 := by rw [div_le_one hp_pos]; linarith
      nlinarith
    have hstep := Real.rpow_le_rpow hmin_nn hmin_le_sqrt hexp_nn
    have hAB_nn : 0 ≤ A * B := mul_nonneg hA_nn hB_nn
    have hright : (Real.sqrt (A * B)) ^ (2 * (1 - 1 / p)) =
        (A * B) ^ (1 / q) := by
      rw [Real.sqrt_eq_rpow, hexp_eq]
      rw [← Real.rpow_mul hAB_nn (1 / 2) (2 / q)]
      congr 1
      field_simp [hq.ne'] <;> ring
    rw [hright, Real.mul_rpow hA_nn hB_nn] at hstep
    have hfac := trkA4_g2_factor_eq hC1 hC2 ha hν hhpos hq
    exact hstep.trans_eq (by simpa [A, B] using hfac)

/-- Time integral of `√(t-s)` over `Ioc 0 t`, bounded by `T^{3/2}` up to a factor
`max 1 T`. -/
lemma trkA4_lintegral_sqrt_sub_le {T t : ℝ} (_ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Real.sqrt (t - s))) ≤
      ENNReal.ofReal (Real.sqrt (max 1 T) * max 1 T) := by
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ENNReal.ofReal (Real.sqrt (t - s)) ≤
        ENNReal.ofReal (Real.sqrt (max 1 T)) := by
    intro s hs
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    have hsle : s ≤ t := hs.2
    have h1 : t - s ≤ t := by linarith [hs.1]
    exact h1.trans (htT.trans (le_max_right 1 T))
  have hmeas : Measurable (fun _ : ℝ => ENNReal.ofReal (Real.sqrt (max 1 T))) :=
    measurable_const
  calc (∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Real.sqrt (t - s)))
      ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Real.sqrt (max 1 T)) :=
        setLIntegral_mono hmeas hbound
    _ = ENNReal.ofReal (Real.sqrt (max 1 T)) * volume (Set.Ioc (0 : ℝ) t) := by
        rw [setLIntegral_const]
    _ = ENNReal.ofReal (Real.sqrt (max 1 T)) * ENNReal.ofReal t := by
        rw [Real.volume_Ioc]
        congr 1
        ring
    _ = ENNReal.ofReal (Real.sqrt (max 1 T) * t) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ ≤ ENNReal.ofReal (Real.sqrt (max 1 T) * max 1 T) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : 0 ≤ Real.sqrt (max 1 T) := Real.sqrt_nonneg _
        have h2 : t ≤ max 1 T := htT.trans (le_max_right 1 T)
        exact mul_le_mul_of_nonneg_left h2 h1

/-- Final real-variable comparison for the `g₂` time bound: combine the powers of
`a`, `ν`, the constant factors and `(Q+1)`. -/
lemma trkA4_g2_real_final_bound {CU C2 CE Q a ν q p : ℝ}
    (hCU : 0 ≤ CU) (hC2 : 0 ≤ C2) (hCE : 0 ≤ CE) (hQ : 0 ≤ Q)
    (ha : 0 < a) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hq : 0 < q) (hp : 1 < p) (hq1 : 1 ≤ q) (hp1 : 1 ≤ p)
    (hsum : 1 / p + 1 / q = 1)
    (ha4 : a ^ (-(4 : ℝ) / q) ≤ Real.exp (4 / 3)) :
    (CU * C2) ^ (1 / q) * a ^ (-(5 : ℝ) / q) *
        ν ^ (-(1 : ℝ) / (2 * q)) * ν ^ (1 / q) * (CE * a⁻¹) ^ (1 / p) * (Q + 1) ≤
      ((CU * C2 + 1) * (CE + 1) * (Q + 1) * Real.exp (4 / 3)) * a⁻¹ := by
  have hν_nn : 0 ≤ ν := hν.le
  have hp_pos : 0 < p := by linarith
  have ha_inv_nn : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have h1 : (CU * C2) ^ (1 / q) ≤ CU * C2 + 1 :=
    trkA4_g2_rpow_inv_le_add_one (mul_nonneg hCU hC2) (r := q) hq1
  have h2 : CE ^ (1 / p) ≤ CE + 1 :=
    trkA4_g2_rpow_inv_le_add_one hCE (r := p) hp1
  have hν_le1 : ν ^ (1 / (2 * q)) ≤ 1 := by
    have h := Real.rpow_le_rpow hν_nn hν1 (by positivity : 0 ≤ (1 : ℝ) / (2 * q))
    rwa [Real.one_rpow] at h
  have hCEfac : (CE * a⁻¹) ^ (1 / p) = CE ^ (1 / p) * (a⁻¹) ^ (1 / p) :=
    Real.mul_rpow hCE ha_inv_nn
  have hainv : (a⁻¹) ^ (1 / p) = a ^ (-(1 : ℝ) / p) := by
    rw [Real.inv_rpow ha.le (1 / p), ← Real.rpow_neg ha.le (1 / p)]
    congr 1
    ring
  have hνcomb : ν ^ (-(1 : ℝ) / (2 * q)) * ν ^ (1 / q) = ν ^ (1 / (2 * q)) := by
    rw [← Real.rpow_add hν]
    congr 1
    field_simp [hq.ne'] <;> ring
  have hacomb : a ^ (-(5 : ℝ) / q) * a ^ (-(1 : ℝ) / p) =
      a⁻¹ * a ^ (-(4 : ℝ) / q) := by
    have hpq : p + q = p * q := by
      have h := hsum
      field_simp [hp_pos.ne', hq.ne'] at h
      linarith
    have hexp : -(5 : ℝ) / q + (-(1 : ℝ) / p) = -(1 : ℝ) + (-(4 : ℝ) / q) := by
      field_simp [hq.ne', hp_pos.ne']
      nlinarith [hpq]
    rw [← Real.rpow_add ha]
    rw [show a⁻¹ * a ^ (-(4 : ℝ) / q) = a ^ (-(1 : ℝ)) * a ^ (-(4 : ℝ) / q) by
      rw [Real.rpow_neg_one]]
    rw [← Real.rpow_add ha]
    rw [hexp]
  have hLHS : (CU * C2) ^ (1 / q) * a ^ (-(5 : ℝ) / q) *
        ν ^ (-(1 : ℝ) / (2 * q)) * ν ^ (1 / q) * (CE * a⁻¹) ^ (1 / p) * (Q + 1) =
      a⁻¹ * ((CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) *
        ν ^ (1 / (2 * q)) * CE ^ (1 / p) * (Q + 1)) := by
    rw [hCEfac, hainv]
    calc (CU * C2) ^ (1 / q) * a ^ (-(5 : ℝ) / q) *
          ν ^ (-(1 : ℝ) / (2 * q)) * ν ^ (1 / q) *
          (CE ^ (1 / p) * a ^ (-(1 : ℝ) / p)) * (Q + 1)
        = (a ^ (-(5 : ℝ) / q) * a ^ (-(1 : ℝ) / p)) *
            ((CU * C2) ^ (1 / q) * (ν ^ (-(1 : ℝ) / (2 * q)) * ν ^ (1 / q)) *
              CE ^ (1 / p) * (Q + 1)) := by ring
      _ = (a⁻¹ * a ^ (-(4 : ℝ) / q)) *
            ((CU * C2) ^ (1 / q) * ν ^ (1 / (2 * q)) *
              CE ^ (1 / p) * (Q + 1)) := by rw [hacomb, hνcomb]
      _ = a⁻¹ * ((CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) *
            ν ^ (1 / (2 * q)) * CE ^ (1 / p) * (Q + 1)) := by ring
  rw [hLHS]
  have hmain : (CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) *
      ν ^ (1 / (2 * q)) * CE ^ (1 / p) * (Q + 1) ≤
      (CU * C2 + 1) * (CE + 1) * (Q + 1) * Real.exp (4 / 3) := by
    have hstep1 : (CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) ≤
        (CU * C2 + 1) * Real.exp (4 / 3) :=
      mul_le_mul h1 ha4 (Real.rpow_nonneg ha.le _) (by positivity)
    have hstep2 : (CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) * ν ^ (1 / (2 * q)) ≤
        (CU * C2 + 1) * Real.exp (4 / 3) := by
      calc (CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) * ν ^ (1 / (2 * q))
          ≤ ((CU * C2 + 1) * Real.exp (4 / 3)) * ν ^ (1 / (2 * q)) :=
            mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg hν_nn _)
        _ ≤ ((CU * C2 + 1) * Real.exp (4 / 3)) * 1 :=
            mul_le_mul_of_nonneg_left hν_le1 (by positivity)
        _ = (CU * C2 + 1) * Real.exp (4 / 3) := by ring
    have hstep3 : (CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) *
        ν ^ (1 / (2 * q)) * CE ^ (1 / p) ≤
        (CU * C2 + 1) * Real.exp (4 / 3) * (CE + 1) := by
      calc (CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) *
            ν ^ (1 / (2 * q)) * CE ^ (1 / p)
          ≤ ((CU * C2 + 1) * Real.exp (4 / 3)) * CE ^ (1 / p) :=
            mul_le_mul_of_nonneg_right hstep2 (Real.rpow_nonneg hCE _)
        _ ≤ ((CU * C2 + 1) * Real.exp (4 / 3)) * (CE + 1) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (CU * C2 + 1) * Real.exp (4 / 3) * (CE + 1) := by ring
    have hQ1 : 0 ≤ Q + 1 := by linarith
    calc (CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) *
          ν ^ (1 / (2 * q)) * CE ^ (1 / p) * (Q + 1)
        ≤ ((CU * C2 + 1) * Real.exp (4 / 3) * (CE + 1)) * (Q + 1) :=
          mul_le_mul_of_nonneg_right hstep3 hQ1
      _ = (CU * C2 + 1) * (CE + 1) * (Q + 1) * Real.exp (4 / 3) := by ring
  have hainv_nn' : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  calc a⁻¹ * ((CU * C2) ^ (1 / q) * a ^ (-(4 : ℝ) / q) *
        ν ^ (1 / (2 * q)) * CE ^ (1 / p) * (Q + 1))
      ≤ a⁻¹ * ((CU * C2 + 1) * (CE + 1) * (Q + 1) * Real.exp (4 / 3)) :=
        mul_le_mul_of_nonneg_left hmain hainv_nn'
    _ = ((CU * C2 + 1) * (CE + 1) * (Q + 1) * Real.exp (4 / 3)) * a⁻¹ := by ring

end VPFPChaos.Tracking.A4
