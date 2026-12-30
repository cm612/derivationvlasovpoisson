module

public import RieszChaos.ProofsB.E3Grad.SG7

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

lemma dyadic_term_eq_of_one_le {Δ a : ℝ} (hΔ1 : 1 < Δ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    min (Real.sqrt Δ / a) (Δ / a ^ (3 / 2 : ℝ)) = Real.sqrt Δ / a := by
  have ha32pos : 0 < a ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have hle : Real.sqrt Δ / a ≤ Δ / a ^ (3 / 2 : ℝ) := by
    rw [div_le_div_iff₀ ha0 ha32pos]
    have hsqrtΔ0 : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
    have hsqrt_a : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr ha1
    have hsqrtΔ_le_Δ : Real.sqrt Δ ≤ Δ := by
      have h1 : (1 : ℝ) ≤ Δ := le_of_lt hΔ1
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt Δ := by
        have := Real.sqrt_le_sqrt h1
        simpa using this
      calc Real.sqrt Δ ≤ Real.sqrt Δ * Real.sqrt Δ := by
            nlinarith [hsqrtΔ0, hsqrt1]
        _ = Δ := Real.mul_self_sqrt (by linarith)
    have ha32 : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha0,
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [ha32]
    have hprod : Real.sqrt Δ * Real.sqrt a ≤ Δ := by
      calc Real.sqrt Δ * Real.sqrt a ≤ Real.sqrt Δ * 1 :=
            mul_le_mul_of_nonneg_left hsqrt_a hsqrtΔ0
        _ = Real.sqrt Δ := mul_one _
        _ ≤ Δ := hsqrtΔ_le_Δ
    calc Real.sqrt Δ * (a * Real.sqrt a) = a * (Real.sqrt Δ * Real.sqrt a) := by ring
      _ ≤ a * Δ := mul_le_mul_of_nonneg_left hprod ha0.le
      _ = Δ * a := by ring
  exact min_eq_left hle

set_option maxHeartbeats 790000 in
lemma dyadic_shell_sum_le_general :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d Δ : ℝ), 0 < d → d < 1 → 0 ≤ Δ →
      ∀ J : ℕ, dyadRadius J ≤ d → d < 2 * dyadRadius J →
        (∑ j ∈ Finset.range J,
            min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ))) ≤
          C * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
  obtain ⟨Cdy, hCdy0, hCdy⟩ := eq_softgrad_dyadic
  refine ⟨max Cdy 2, le_trans hCdy0 (le_max_left _ _), ?_⟩
  intro d Δ hd0 hd1 hΔ0 J hJle hJge
  by_cases hΔle : Δ ≤ 1
  · have h := hCdy d Δ hd0 hd1 hΔ0 hΔle J hJle hJge
    have hCdy_le : Cdy ≤ max Cdy 2 := le_max_left _ _
    have hC0 : 0 ≤ max Cdy 2 := le_trans hCdy0 hCdy_le
    have hX0 : 0 ≤ (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
      have hmin0 : 0 ≤ min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
        refine le_min (Real.sqrt_nonneg Δ) ?_
        positivity
      positivity
    calc (∑ j ∈ Finset.range J,
          min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ)))
        ≤ Cdy * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := h
      _ ≤ max Cdy 2 * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
          have h1 : Cdy * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) ≤
              max Cdy 2 * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) :=
            mul_le_mul_of_nonneg_right hCdy_le hX0
          simpa [mul_assoc] using h1
  · have hΔgt : 1 < Δ := lt_of_not_ge hΔle
    have hterm : ∀ j : ℕ,
        min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ)) =
          Real.sqrt Δ * (2 : ℝ) ^ j := by
      intro j
      have ha0 : 0 < dyadRadius j := dyadRadius_pos j
      have ha1 : dyadRadius j ≤ 1 := dyadRadius_le_one j
      rw [dyadic_term_eq_of_one_le hΔgt ha0 ha1, div_eq_mul_inv,
        dyadRadius_inv_eq_pow_two j]
    have hsum_eq : (∑ j ∈ Finset.range J,
        min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ))) =
        Real.sqrt Δ * ∑ j ∈ Finset.range J, (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => hterm j)
    have hmin_eq : min (Real.sqrt Δ) (Δ / Real.sqrt d) = Real.sqrt Δ :=
      min_eq_left (sqrt_le_div_sqrt_of_le hd0 hΔ0 (le_of_lt (lt_trans hd1 hΔgt)))
    rw [hmin_eq, hsum_eq]
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    have h2Jle : (2 : ℝ) ^ J ≤ 2 / d := by
      have hdy : dyadRadius J = ((2 : ℝ) ^ J)⁻¹ := dyadRadius_eq_inv_pow_two J
      have h1 : d < 2 * ((2 : ℝ) ^ J)⁻¹ := by simpa [hdy] using hJge
      have h2 : d * (2 : ℝ) ^ J < 2 := by
        have hmul := mul_lt_mul_of_pos_right h1 hpowpos
        have hcancel : 2 * ((2 : ℝ) ^ J)⁻¹ * (2 : ℝ) ^ J = 2 := by
          field_simp [hpowpos.ne']
        rwa [hcancel] at hmul
      rw [le_div_iff₀ hd0]
      linarith [mul_comm d ((2 : ℝ) ^ J)]
    have hgeom : (∑ j ∈ Finset.range J, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ J := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) J]
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ J := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 - 1)]
      nlinarith
    have hsqrtΔ0 : 0 ≤ Real.sqrt Δ := Real.sqrt_nonneg Δ
    have hsum_bound : (∑ j ∈ Finset.range J, (2 : ℝ) ^ j) ≤ 2 / d := hgeom.trans h2Jle
    have hCge : (2 : ℝ) ≤ max Cdy 2 := le_max_right _ _
    have hX0 : 0 ≤ (1 / d) * Real.sqrt Δ := by positivity
    calc Real.sqrt Δ * ∑ j ∈ Finset.range J, (2 : ℝ) ^ j
        ≤ Real.sqrt Δ * (2 / d) :=
          mul_le_mul_of_nonneg_left hsum_bound hsqrtΔ0
      _ = 2 * ((1 / d) * Real.sqrt Δ) := by ring
      _ ≤ max Cdy 2 * ((1 / d) * Real.sqrt Δ) :=
          mul_le_mul_of_nonneg_right hCge hX0
      _ = max Cdy 2 * (1 / d) * Real.sqrt Δ := by ring
