module

public import RieszChaos.ProofsB.E3Grad.SG6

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

lemma div_sqrt_le_sqrt_of_le {d Δ : ℝ} (hd : 0 < d) (hΔ : 0 ≤ Δ) (h : Δ ≤ d) :
    Δ / Real.sqrt d ≤ Real.sqrt Δ := by
  have hdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rw [div_le_iff₀ hdpos]
  calc Δ = Real.sqrt Δ * Real.sqrt Δ := (Real.mul_self_sqrt hΔ).symm
    _ ≤ Real.sqrt Δ * Real.sqrt d :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg Δ)

lemma sqrt_le_div_sqrt_of_le {d Δ : ℝ} (hd : 0 < d) (hΔ : 0 ≤ Δ) (h : d ≤ Δ) :
    Real.sqrt Δ ≤ Δ / Real.sqrt d := by
  have hdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rw [le_div_iff₀ hdpos]
  calc Real.sqrt Δ * Real.sqrt d = Real.sqrt (Δ * d) :=
        (Real.sqrt_mul hΔ d).symm
    _ ≤ Real.sqrt (Δ * Δ) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hΔ)
    _ = Δ := by
        rw [show Δ * Δ = Δ ^ 2 by ring, Real.sqrt_sq hΔ]

lemma one_add_log_inv_le_two_div {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    1 + Real.log (1 / d) ≤ 2 / d := by
  have hlog : Real.log (1 / d) ≤ 1 / d := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / d by positivity)
    have : (1 / d : ℝ) - 1 ≤ 1 / d := by linarith
    exact h.trans this
  have h3 : (1 : ℝ) + 1 / d ≤ 2 / d := by
    have hrew : (1 : ℝ) + 1 / d = (d + 1) / d := by field_simp [hd0.ne']
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hd0.le
    linarith
  linarith

set_option maxHeartbeats 790000 in
lemma far_centring_const_le {Cf Cc T0 d Δ : ℝ}
    (hCf0 : 0 ≤ Cf) (hCc0 : 0 ≤ Cc) (hT0 : 0 < T0)
    (hd0 : 0 < d) (hd1 : d < 1) (hΔ0 : 0 ≤ Δ) (hΔT : Δ ≤ T0) :
    Cf * Δ + Cc * (1 + Real.log (1 / d)) * Δ ≤
      4 * (Cf + Cc) * (1 + Real.sqrt T0) * (1 / d) *
        min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
  have hlog := one_add_log_inv_le_two_div hd0 hd1
  have hsqrtT : 0 ≤ Real.sqrt T0 := Real.sqrt_nonneg T0
  have hsqrtdpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have h1le : (1 : ℝ) ≤ 1 + Real.sqrt T0 := by linarith
  have hCbig : 0 ≤ 4 * (Cf + Cc) * (1 + Real.sqrt T0) := by positivity
  by_cases hcase : Δ ≤ d
  · -- the minimum is Δ / √d
    have hmin : min (Real.sqrt Δ) (Δ / Real.sqrt d) = Δ / Real.sqrt d :=
      min_eq_right (div_sqrt_le_sqrt_of_le hd0 hΔ0 hcase)
    rw [hmin]
    have hX0 : 0 ≤ Δ / Real.sqrt d := by positivity
    -- Δ ≤ (Δ / √d)
    have hΔleX : Δ ≤ Δ / Real.sqrt d := by
      rw [le_div_iff₀ hsqrtdpos]
      have hsqrtle : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hmul : Δ * Real.sqrt d ≤ Δ * 1 :=
        mul_le_mul_of_nonneg_left hsqrtle hΔ0
      nlinarith [hΔ0, hmul]
    -- Δ / √d ≤ (1/d) * (Δ / √d)
    have hXle : Δ / Real.sqrt d ≤ (1 / d) * (Δ / Real.sqrt d) := by
      have hd_on : (1 : ℝ) ≤ 1 / d := by
        rw [le_div_iff₀ hd0]; linarith
      simpa using mul_le_mul_of_nonneg_right hd_on hX0
    have hΔle : Δ ≤ (1 / d) * (Δ / Real.sqrt d) := hΔleX.trans hXle
    have h1 : Cf * Δ ≤ Cf * ((1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d))) := by
      have hA : Δ ≤ (1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d)) := by
        calc Δ ≤ (1 / d) * (Δ / Real.sqrt d) := hΔle
          _ ≤ (1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d)) := by
              calc (1 / d) * (Δ / Real.sqrt d) =
                    1 * ((1 / d) * (Δ / Real.sqrt d)) := by ring
                _ ≤ (1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d)) :=
                    mul_le_mul_of_nonneg_right h1le (by positivity)
      exact mul_le_mul_of_nonneg_left hA hCf0
    have h2 : Cc * (1 + Real.log (1 / d)) * Δ ≤
        Cc * (2 * ((1 / d) * (Δ / Real.sqrt d))) := by
      have hlogΔ : (1 + Real.log (1 / d)) * Δ ≤ (2 / d) * Δ :=
        mul_le_mul_of_nonneg_right hlog hΔ0
      have hstep : (2 / d) * Δ ≤ (2 / d) * (Δ / Real.sqrt d) :=
        mul_le_mul_of_nonneg_left hΔleX (by positivity)
      have hcomb : (1 + Real.log (1 / d)) * Δ ≤
          2 * ((1 / d) * (Δ / Real.sqrt d)) := by
        calc (1 + Real.log (1 / d)) * Δ ≤ (2 / d) * Δ := hlogΔ
          _ ≤ (2 / d) * (Δ / Real.sqrt d) := hstep
          _ = 2 * ((1 / d) * (Δ / Real.sqrt d)) := by ring
      have := mul_le_mul_of_nonneg_left hcomb hCc0
      calc Cc * (1 + Real.log (1 / d)) * Δ =
            Cc * ((1 + Real.log (1 / d)) * Δ) := by ring
        _ ≤ Cc * (2 * ((1 / d) * (Δ / Real.sqrt d))) := this
    have htotal : Cf * Δ + Cc * (1 + Real.log (1 / d)) * Δ ≤
        (Cf + 2 * Cc) * (1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d)) := by
      calc Cf * Δ + Cc * (1 + Real.log (1 / d)) * Δ
          ≤ Cf * ((1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d))) +
            Cc * (2 * ((1 / d) * (Δ / Real.sqrt d))) := add_le_add h1 h2
        _ ≤ (Cf + 2 * Cc) * (1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d)) := by
            have h2le : Cc * (2 * ((1 / d) * (Δ / Real.sqrt d))) ≤
                Cc * (2 * (1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d))) := by
              refine mul_le_mul_of_nonneg_left ?_ hCc0
              have := mul_le_mul_of_nonneg_left h1le (by positivity : 0 ≤ 2 * (Δ / Real.sqrt d))
              nlinarith
            linarith
    have hcoef : Cf + 2 * Cc ≤ 4 * (Cf + Cc) := by nlinarith [hCf0, hCc0]
    calc Cf * Δ + Cc * (1 + Real.log (1 / d)) * Δ
        ≤ (Cf + 2 * Cc) * (1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d)) := htotal
      _ ≤ (4 * (Cf + Cc)) * (1 + Real.sqrt T0) * ((1 / d) * (Δ / Real.sqrt d)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hcoef (by linarith)
      _ = 4 * (Cf + Cc) * (1 + Real.sqrt T0) * (1 / d) * (Δ / Real.sqrt d) := by ring
  · have hdlt : d < Δ := lt_of_not_ge hcase
    have hmin : min (Real.sqrt Δ) (Δ / Real.sqrt d) = Real.sqrt Δ :=
      min_eq_left (sqrt_le_div_sqrt_of_le hd0 hΔ0 hdlt.le)
    rw [hmin]
    have hX0 : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
    have hΔeq : Δ = Real.sqrt Δ * Real.sqrt Δ := (Real.mul_self_sqrt hΔ0).symm
    have hΔle : Δ ≤ Real.sqrt T0 * Real.sqrt Δ := by
      calc Δ = Real.sqrt Δ * Real.sqrt Δ := hΔeq
        _ ≤ Real.sqrt T0 * Real.sqrt Δ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hΔT) hX0
    have h1 : Cf * Δ ≤ (Cf * Real.sqrt T0) * Real.sqrt Δ := by
      calc Cf * Δ ≤ Cf * (Real.sqrt T0 * Real.sqrt Δ) :=
            mul_le_mul_of_nonneg_left hΔle hCf0
        _ = (Cf * Real.sqrt T0) * Real.sqrt Δ := by ring
    have h2 : Cc * (1 + Real.log (1 / d)) * Δ ≤
        (2 * Cc * Real.sqrt T0 / d) * Real.sqrt Δ := by
      have hlogΔ : (1 + Real.log (1 / d)) * Δ ≤ (2 / d) * Δ :=
        mul_le_mul_of_nonneg_right hlog hΔ0
      have hstep : (2 / d) * Δ ≤ (2 / d) * (Real.sqrt T0 * Real.sqrt Δ) :=
        mul_le_mul_of_nonneg_left hΔle (by positivity)
      have hcomb : (1 + Real.log (1 / d)) * Δ ≤
          (2 / d) * (Real.sqrt T0 * Real.sqrt Δ) := hlogΔ.trans hstep
      have hmul := mul_le_mul_of_nonneg_left hcomb hCc0
      calc Cc * (1 + Real.log (1 / d)) * Δ =
            Cc * ((1 + Real.log (1 / d)) * Δ) := by ring
        _ ≤ Cc * ((2 / d) * (Real.sqrt T0 * Real.sqrt Δ)) := hmul
        _ = (2 * Cc * Real.sqrt T0 / d) * Real.sqrt Δ := by ring
    have htotal : Cf * Δ + Cc * (1 + Real.log (1 / d)) * Δ ≤
        (Cf * Real.sqrt T0 + 2 * Cc * Real.sqrt T0 / d) * Real.sqrt Δ := by
      calc Cf * Δ + Cc * (1 + Real.log (1 / d)) * Δ
          ≤ (Cf * Real.sqrt T0) * Real.sqrt Δ +
            (2 * Cc * Real.sqrt T0 / d) * Real.sqrt Δ := add_le_add h1 h2
        _ = (Cf * Real.sqrt T0 + 2 * Cc * Real.sqrt T0 / d) * Real.sqrt Δ := by ring
    have hcoef : Cf * Real.sqrt T0 + 2 * Cc * Real.sqrt T0 / d ≤
        4 * (Cf + Cc) * (1 + Real.sqrt T0) / d := by
      rw [le_div_iff₀ hd0]
      have hsum : d * (Cf * Real.sqrt T0 + 2 * Cc * Real.sqrt T0 / d) ≤
          (Cf + 2 * Cc) * Real.sqrt T0 := by
        have hterm1 : d * (Cf * Real.sqrt T0) ≤ Cf * Real.sqrt T0 := by
          have hdle : d ≤ 1 := le_of_lt hd1
          have hnn : 0 ≤ Cf * Real.sqrt T0 := mul_nonneg hCf0 hsqrtT
          nlinarith [hnn, hdle, hd0]
        have hterm2 : d * (2 * Cc * Real.sqrt T0 / d) = 2 * Cc * Real.sqrt T0 := by
          field_simp [hd0.ne']
        calc d * (Cf * Real.sqrt T0 + 2 * Cc * Real.sqrt T0 / d)
            = d * (Cf * Real.sqrt T0) + d * (2 * Cc * Real.sqrt T0 / d) := by ring
          _ ≤ Cf * Real.sqrt T0 + 2 * Cc * Real.sqrt T0 := by
              rw [hterm2]; linarith
          _ = (Cf + 2 * Cc) * Real.sqrt T0 := by ring
      have hRHS : (Cf + 2 * Cc) * Real.sqrt T0 ≤
          4 * (Cf + Cc) * (1 + Real.sqrt T0) := by
        have h1' : Cf + 2 * Cc ≤ 4 * (Cf + Cc) := by nlinarith [hCf0, hCc0]
        have hnn : 0 ≤ 4 * (Cf + Cc) := by positivity
        calc (Cf + 2 * Cc) * Real.sqrt T0
            ≤ (4 * (Cf + Cc)) * Real.sqrt T0 :=
              mul_le_mul_of_nonneg_right h1' hsqrtT
          _ ≤ (4 * (Cf + Cc)) * (1 + Real.sqrt T0) := by
              refine mul_le_mul_of_nonneg_left ?_ hnn
              linarith
          _ = 4 * (Cf + Cc) * (1 + Real.sqrt T0) := by ring
      rw [mul_comm (Cf * Real.sqrt T0 + 2 * Cc * Real.sqrt T0 / d) d]
      exact hsum.trans hRHS
    calc Cf * Δ + Cc * (1 + Real.log (1 / d)) * Δ
        ≤ (Cf * Real.sqrt T0 + 2 * Cc * Real.sqrt T0 / d) * Real.sqrt Δ := htotal
      _ ≤ (4 * (Cf + Cc) * (1 + Real.sqrt T0) / d) * Real.sqrt Δ :=
          mul_le_mul_of_nonneg_right hcoef hX0
      _ = 4 * (Cf + Cc) * (1 + Real.sqrt T0) * (1 / d) * Real.sqrt Δ := by ring
