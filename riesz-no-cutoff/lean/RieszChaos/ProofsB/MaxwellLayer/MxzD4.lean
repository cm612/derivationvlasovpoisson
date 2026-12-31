module

public import RieszChaos.ProofsB.MaxwellLayer.MxzD3

/-! # Real inequalities and integral bounds for the assembly of `mxz_one` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The final real inequality: the overlap bound with `A = AC √τ` and
`R = D1 ρ + D2 + τ² G X`, where `τ ρ = √τ`, is at most `C (√τ + τ³ X)`. -/
theorem mxz_final_real {τ t K AC D1 D2 V G X ρ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hK : 0 ≤ K) (hAC : 0 ≤ AC) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2)
    (hV : 0 ≤ V) (hG : 0 ≤ G) (hX : 0 ≤ X) (hρ0 : 0 ≤ ρ) (hρ : τ * ρ = Real.sqrt τ) :
    2 * K * (AC * Real.sqrt τ) + t * (K * ((D1 * ρ + D2 + τ ^ 2 * (G * X)) + V)) ≤
      (2 * K * AC + K * (D1 + D2 + V) + K * G) * (Real.sqrt τ + τ ^ 3 * X) := by
  have hs0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  have hs1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr hτ1
  have hτs : τ ≤ Real.sqrt τ := by nlinarith
  have hR : 0 ≤ D1 * ρ + D2 + τ ^ 2 * (G * X) + V := by positivity
  have hstep1 : t * (K * ((D1 * ρ + D2 + τ ^ 2 * (G * X)) + V)) ≤
      τ * (K * ((D1 * ρ + D2 + τ ^ 2 * (G * X)) + V)) :=
    mul_le_mul_of_nonneg_right htτ (mul_nonneg hK hR)
  have hstep2 : τ * (K * ((D1 * ρ + D2 + τ ^ 2 * (G * X)) + V)) =
      K * (D1 * Real.sqrt τ + D2 * τ + τ ^ 3 * (G * X) + V * τ) := by
    rw [← hρ]
    ring
  have hstep3 : K * (D1 * Real.sqrt τ + D2 * τ + τ ^ 3 * (G * X) + V * τ) ≤
      K * ((D1 + D2 + V) * Real.sqrt τ + τ ^ 3 * (G * X)) := by
    apply mul_le_mul_of_nonneg_left _ hK
    nlinarith [mul_le_mul_of_nonneg_left hτs hD2, mul_le_mul_of_nonneg_left hτs hV]
  have hfin : 2 * K * (AC * Real.sqrt τ) + K * ((D1 + D2 + V) * Real.sqrt τ + τ ^ 3 * (G * X)) ≤
      (2 * K * AC + K * (D1 + D2 + V) + K * G) * (Real.sqrt τ + τ ^ 3 * X) := by
    have h3 : 0 ≤ τ ^ 3 * X := by positivity
    have hKG : 0 ≤ K * G := mul_nonneg hK hG
    have hc1 : 0 ≤ 2 * K * AC + K * (D1 + D2 + V) := by positivity
    have e : K * (G * X) * τ ^ 3 = K * G * (τ ^ 3 * X) := by ring
    nlinarith [mul_nonneg hKG hs0, mul_nonneg hc1 h3, mul_nonneg hKG h3]
  calc 2 * K * (AC * Real.sqrt τ) + t * (K * ((D1 * ρ + D2 + τ ^ 2 * (G * X)) + V))
      ≤ 2 * K * (AC * Real.sqrt τ) + τ * (K * ((D1 * ρ + D2 + τ ^ 2 * (G * X)) + V)) :=
        by linarith [hstep1]
    _ = 2 * K * (AC * Real.sqrt τ) + K * (D1 * Real.sqrt τ + D2 * τ + τ ^ 3 * (G * X) + V * τ) := by
        rw [hstep2]
    _ ≤ 2 * K * (AC * Real.sqrt τ) + K * ((D1 + D2 + V) * Real.sqrt τ + τ ^ 3 * (G * X)) := by
        linarith [hstep3]
    _ ≤ _ := hfin

/-- A common polynomial bound for two functions with polynomial bounds of their own. -/
theorem mxz_poly_common {c : Pos → Pos} {a : Phase → Pos} {k₁ k₂ : ℕ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc : ∀ x, ‖c x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁)
    (ha : ∀ z, ‖a z‖ ≤ C₂ * japaneseBracket z ^ k₂) :
    (∀ x, ‖c x‖ ≤ (C₁ + C₂) * (1 + ‖x‖) ^ (k₁ + k₂)) ∧
      (∀ z, ‖a z‖ ≤ (C₁ + C₂) * japaneseBracket z ^ (k₁ + k₂)) := by
  constructor
  · intro x
    have hx : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have h1 : (1 + ‖x‖) ^ k₁ ≤ (1 + ‖x‖) ^ (k₁ + k₂) := pow_le_pow_right₀ hx (by omega)
    have h2 : 0 ≤ (1 + ‖x‖) ^ (k₁ + k₂) := by positivity
    calc ‖c x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁ := hc x
      _ ≤ C₁ * (1 + ‖x‖) ^ (k₁ + k₂) := mul_le_mul_of_nonneg_left h1 hC₁
      _ ≤ (C₁ + C₂) * (1 + ‖x‖) ^ (k₁ + k₂) := mul_le_mul_of_nonneg_right (by linarith) h2
  · intro z
    have hz : (1 : ℝ) ≤ japaneseBracket z := RieszChaos.Proofs.pr_jb_one_le z
    have h1 : japaneseBracket z ^ k₂ ≤ japaneseBracket z ^ (k₁ + k₂) :=
      pow_le_pow_right₀ hz (by omega)
    have h2 : 0 ≤ japaneseBracket z ^ (k₁ + k₂) := by positivity
    calc ‖a z‖ ≤ C₂ * japaneseBracket z ^ k₂ := ha z
      _ ≤ C₂ * japaneseBracket z ^ (k₁ + k₂) := by
          exact mul_le_mul_of_nonneg_left h1 hC₂
      _ ≤ (C₁ + C₂) * japaneseBracket z ^ (k₁ + k₂) := mul_le_mul_of_nonneg_right (by linarith) h2

/-- The integral of `|w|` for a probability measure, from the second moment of `w`. -/
theorem mxz_L1_of_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} {τ C : ℝ} (hτ : 0 < τ) (hw : Measurable w)
    (hw2 : Integrable (fun Z => w Z ^ 2) μ) (hC : ∫ Z, w Z ^ 2 ∂μ ≤ C * τ) :
    Integrable (fun Z => |w Z|) μ ∧ ∫ Z, |w Z| ∂μ ≤ (C + 1) * Real.sqrt τ / 2 := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  have hpt : ∀ Z, 2 * Real.sqrt τ * |w Z| ≤ w Z ^ 2 + τ := fun Z =>
    mxz_abs_le_pair (w Z) τ hτ.le
  have hg : Integrable (fun Z => (w Z ^ 2 + τ) / (2 * Real.sqrt τ)) μ :=
    ((hw2.add (integrable_const τ)).div_const _)
  have hint : Integrable (fun Z => |w Z|) μ := by
    refine hg.mono' hw.abs.aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_eq_abs, abs_abs, le_div_iff₀ (by positivity)]
    linarith [hpt Z]
  refine ⟨hint, ?_⟩
  have h1 : ∫ Z, 2 * Real.sqrt τ * |w Z| ∂μ ≤ ∫ Z, (w Z ^ 2 + τ) ∂μ :=
    integral_mono (hint.const_mul _) (hw2.add (integrable_const τ)) (fun Z => hpt Z)
  rw [integral_const_mul, integral_add hw2 (integrable_const τ), integral_const] at h1
  simp only [probReal_univ, smul_eq_mul] at h1
  have h2 : 2 * Real.sqrt τ * ∫ Z, |w Z| ∂μ ≤ (C + 1) * τ := by linarith
  have h3 : 2 * Real.sqrt τ * ∫ Z, |w Z| ∂μ ≤ (C + 1) * (Real.sqrt τ * Real.sqrt τ) := by
    rw [hsq]; exact h2
  have h4 : ∫ Z, |w Z| ∂μ ≤ (C + 1) * Real.sqrt τ / 2 := by
    nlinarith [h3]
  exact h4

end RieszChaos.ProofsB.Mxw
