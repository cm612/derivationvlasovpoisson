module

public import VPFPChaos.Tracking.A4.G2Aux

/-!
# A4 support: elementary bounds for the `g₂` step using only the first sup branch

The `g₂` time bound does not actually need the second pointwise branch
`U ≲ a⁻²/√(ν h)`: the first branch `‖G‖ ≤ C h a⁻³` already gives the time
power `(t-s)^{2/q}`, whose integral over `[0,t]` is bounded by `T^{3/q}`.  Since
`T^{3/q}` and `a^{-5/q}` are uniformly bounded for `q = ⌈L⌉` and `a = (L²/N)^{1/3}`,
Hölder's inequality in time gives `ν ∫₀ᵗ g₂ ≲ a⁻¹`.  This file collects these
elementary bounds.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Time integral of `(t-s)²` over `Ioc 0 t`, bounded by `(max 1 T)³`. -/
lemma trkA4_lintegral_sq_sub_le {T t : ℝ} (_ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ 2)) ≤
      ENNReal.ofReal ((max 1 T) ^ 3) := by
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ENNReal.ofReal ((t - s) ^ 2) ≤
        ENNReal.ofReal ((max 1 T) ^ 2) := by
    intro s hs
    apply ENNReal.ofReal_le_ofReal
    have hsle : s ≤ t := hs.2
    have h1 : 0 ≤ t - s := by linarith [hs.1]
    have h2 : t - s ≤ max 1 T := by
      have : t - s ≤ t := by linarith [hs.1]
      exact this.trans (htT.trans (le_max_right 1 T))
    exact pow_le_pow_left₀ h1 h2 2
  have hmeas : Measurable (fun _ : ℝ => ENNReal.ofReal ((max 1 T) ^ 2)) :=
    measurable_const
  have hTm : 0 ≤ max 1 T := by
    have := le_max_left (1 : ℝ) T
    linarith
  calc (∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((t - s) ^ 2))
      ≤ ∫⁻ _s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((max 1 T) ^ 2) :=
        setLIntegral_mono hmeas hbound
    _ = ENNReal.ofReal ((max 1 T) ^ 2) * ENNReal.ofReal t := by
        rw [setLIntegral_const, Real.volume_Ioc]
        congr 1
        ring
    _ = ENNReal.ofReal ((max 1 T) ^ 2 * t) := by
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((max 1 T) ^ 3) := by
        apply ENNReal.ofReal_le_ofReal
        have h2 : (max 1 T) ^ 2 * t ≤ (max 1 T) ^ 2 * max 1 T :=
          mul_le_mul_of_nonneg_left (htT.trans (le_max_right 1 T)) (by positivity)
        calc (max 1 T) ^ 2 * t ≤ (max 1 T) ^ 2 * max 1 T := h2
          _ = (max 1 T) ^ 3 := by ring

/-- Rewriting the first sup branch `C a⁻³ h` to the `g₂` time factor. -/
lemma trkA4_sup_branch_rpow_le {CU a h p q : ℝ}
    (hCU : 0 ≤ CU) (ha : 0 < a) (hh : 0 ≤ h)
    (hp : 1 < p) (hq : 0 < q) (hsum : 1 / p + 1 / q = 1) :
    (CU * a ^ (-(3 : ℝ)) * h) ^ (2 * (1 - 1 / p)) ≤
      CU ^ (2 / q) * a ^ (-(6 : ℝ) / q) * (h ^ 2) ^ (1 / q) := by
  have hp_pos : 0 < p := by linarith
  have h1p : 1 / p = 1 - 1 / q := by linarith
  have hexp : 2 * (1 - 1 / p) = 2 / q := by
    rw [h1p]
    field_simp [hq.ne']
    norm_num
  rw [hexp]
  have hA_nn : 0 ≤ CU * a ^ (-(3 : ℝ)) :=
    mul_nonneg hCU (Real.rpow_nonneg ha.le _)
  rw [show CU * a ^ (-(3 : ℝ)) * h = (CU * a ^ (-(3 : ℝ))) * h by ring,
    Real.mul_rpow hA_nn hh, Real.mul_rpow hCU (Real.rpow_nonneg ha.le _)]
  rw [← Real.rpow_mul ha.le (-(3 : ℝ)) (2 / q)]
  rw [show (2 : ℝ) / q = 2 * (1 / q) by ring, Real.rpow_mul hh 2 (1 / q)]
  have hexp_a : -(3 : ℝ) * (2 * (1 / q)) = -(6 : ℝ) / q := by ring
  rw [hexp_a]
  apply le_of_eq
  rw [Real.rpow_ofNat]

/-- The `a^{-5/q}` factor is uniformly bounded by `exp (5/3)`. -/
lemma trkA4_a_rpow_neg_five_div_q_le {N : ℕ} (hN : 2 ≤ N) :
    (trkA4_a N) ^ (-(5 : ℝ) / (trkA4_q N : ℝ)) ≤ Real.exp (5 / 3) :=
  trkA4_a_rpow_neg_const_div_q_le hN (c := 5) (by norm_num)

/-- Final real-variable comparison for the simplified `g₂` bound. -/
lemma trkA4_g2_real_final_bound_simple {CU CE Q a ν q p : ℝ}
    (hCU : 0 ≤ CU) (hCE : 0 ≤ CE) (hQ : 0 ≤ Q)
    (ha : 0 < a) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hq : 0 < q) (hp : 1 < p) (hq1 : 1 ≤ q) (hp1 : 1 ≤ p)
    (hsum : 1 / p + 1 / q = 1)
    (ha5 : a ^ (-(5 : ℝ) / q) ≤ Real.exp (5 / 3)) :
    CU ^ (2 / q) * a ^ (-(6 : ℝ) / q) * ν ^ (1 / q) *
        (CE * a⁻¹) ^ (1 / p) * (Q + 1) ≤
      ((CU ^ 2 + 1) * (CE + 1) * (Q + 1) * Real.exp (5 / 3)) * a⁻¹ := by
  have hp_pos : 0 < p := by linarith
  have hν_nn : 0 ≤ ν := hν.le
  have ha_inv_nn : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hCU2 : CU ^ (2 / q) ≤ CU ^ 2 + 1 := by
    have h : CU ^ (2 / q) = (CU ^ 2) ^ (1 / q) := by
      rw [← Real.rpow_natCast CU 2, ← Real.rpow_mul hCU]
      congr 1
      field_simp [hq.ne']
      norm_num
    rw [h]
    exact trkA4_g2_rpow_inv_le_add_one (sq_nonneg CU) (r := q) hq1
  have hCE_p : CE ^ (1 / p) ≤ CE + 1 :=
    trkA4_g2_rpow_inv_le_add_one hCE (r := p) hp1
  have hν_le1 : ν ^ (1 / q) ≤ 1 := by
    have h := Real.rpow_le_rpow hν_nn hν1 (by positivity : 0 ≤ (1 : ℝ) / q)
    rwa [Real.one_rpow] at h
  have hCEfac : (CE * a⁻¹) ^ (1 / p) = CE ^ (1 / p) * (a⁻¹) ^ (1 / p) :=
    Real.mul_rpow hCE ha_inv_nn
  have hainv : (a⁻¹) ^ (1 / p) = a ^ (-(1 : ℝ) / p) := by
    rw [Real.inv_rpow ha.le (1 / p), ← Real.rpow_neg ha.le (1 / p)]
    congr 1
    ring
  have hacomb : a ^ (-(6 : ℝ) / q) * a ^ (-(1 : ℝ) / p) =
      a⁻¹ * a ^ (-(5 : ℝ) / q) := by
    have hpq : p + q = p * q := by
      have h := hsum
      field_simp [hp_pos.ne', hq.ne'] at h
      linarith
    have hexp : -(6 : ℝ) / q + (-(1 : ℝ) / p) = -(1 : ℝ) + (-(5 : ℝ) / q) := by
      field_simp [hq.ne', hp_pos.ne']
      nlinarith [hpq]
    rw [← Real.rpow_add ha]
    rw [show a⁻¹ * a ^ (-(5 : ℝ) / q) = a ^ (-(1 : ℝ)) * a ^ (-(5 : ℝ) / q) by
      rw [Real.rpow_neg_one]]
    rw [← Real.rpow_add ha]
    rw [hexp]
  have hLHS : CU ^ (2 / q) * a ^ (-(6 : ℝ) / q) * ν ^ (1 / q) *
        (CE * a⁻¹) ^ (1 / p) * (Q + 1) =
      a⁻¹ * (CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q) *
        CE ^ (1 / p) * (Q + 1)) := by
    rw [hCEfac, hainv]
    calc CU ^ (2 / q) * a ^ (-(6 : ℝ) / q) * ν ^ (1 / q) *
          (CE ^ (1 / p) * a ^ (-(1 : ℝ) / p)) * (Q + 1)
        = (a ^ (-(6 : ℝ) / q) * a ^ (-(1 : ℝ) / p)) *
            (CU ^ (2 / q) * ν ^ (1 / q) * CE ^ (1 / p) * (Q + 1)) := by ring
      _ = (a⁻¹ * a ^ (-(5 : ℝ) / q)) *
            (CU ^ (2 / q) * ν ^ (1 / q) * CE ^ (1 / p) * (Q + 1)) := by rw [hacomb]
      _ = a⁻¹ * (CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q) *
            CE ^ (1 / p) * (Q + 1)) := by ring
  rw [hLHS]
  have hmain : CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q) *
      CE ^ (1 / p) * (Q + 1) ≤
      (CU ^ 2 + 1) * (CE + 1) * (Q + 1) * Real.exp (5 / 3) := by
    have hstep1 : CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) ≤
        (CU ^ 2 + 1) * Real.exp (5 / 3) :=
      mul_le_mul hCU2 ha5 (Real.rpow_nonneg ha.le _) (by positivity)
    have hstep2 : CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q) ≤
        (CU ^ 2 + 1) * Real.exp (5 / 3) := by
      calc CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q)
          ≤ ((CU ^ 2 + 1) * Real.exp (5 / 3)) * ν ^ (1 / q) :=
            mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg hν_nn _)
        _ ≤ ((CU ^ 2 + 1) * Real.exp (5 / 3)) * 1 :=
            mul_le_mul_of_nonneg_left hν_le1 (by positivity)
        _ = (CU ^ 2 + 1) * Real.exp (5 / 3) := by ring
    have hstep3 : CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q) *
        CE ^ (1 / p) ≤ (CU ^ 2 + 1) * Real.exp (5 / 3) * (CE + 1) := by
      calc CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q) * CE ^ (1 / p)
          ≤ ((CU ^ 2 + 1) * Real.exp (5 / 3)) * CE ^ (1 / p) :=
            mul_le_mul_of_nonneg_right hstep2 (Real.rpow_nonneg hCE _)
        _ ≤ ((CU ^ 2 + 1) * Real.exp (5 / 3)) * (CE + 1) :=
            mul_le_mul_of_nonneg_left hCE_p (by positivity)
        _ = (CU ^ 2 + 1) * Real.exp (5 / 3) * (CE + 1) := by ring
    have hQ1 : 0 ≤ Q + 1 := by linarith
    calc CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q) *
          CE ^ (1 / p) * (Q + 1)
        ≤ ((CU ^ 2 + 1) * Real.exp (5 / 3) * (CE + 1)) * (Q + 1) :=
          mul_le_mul_of_nonneg_right hstep3 hQ1
      _ = (CU ^ 2 + 1) * (CE + 1) * (Q + 1) * Real.exp (5 / 3) := by ring
  calc a⁻¹ * (CU ^ (2 / q) * a ^ (-(5 : ℝ) / q) * ν ^ (1 / q) *
        CE ^ (1 / p) * (Q + 1))
      ≤ a⁻¹ * ((CU ^ 2 + 1) * (CE + 1) * (Q + 1) * Real.exp (5 / 3)) :=
        mul_le_mul_of_nonneg_left hmain ha_inv_nn
    _ = ((CU ^ 2 + 1) * (CE + 1) * (Q + 1) * Real.exp (5 / 3)) * a⁻¹ := by ring

end VPFPChaos.Tracking.A4
