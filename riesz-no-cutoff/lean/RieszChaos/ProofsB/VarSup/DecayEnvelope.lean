module

public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # A product envelope for the phase density -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A common integrable envelope from the zeroth order bound alone. -/
theorem varSup_decay_envelope (C : ℝ) (hC : 0 ≤ C) :
    ∃ (D : ℝ≥0∞) (g : Pos → ℝ≥0∞), D < ⊤ ∧ Measurable g ∧
      (∀ v, g v ≤ 1) ∧ (∫⁻ v, g v) ≤ 1 ∧
      ∀ f : Phase → ℝ, (∀ z, 0 < f z) → (∀ z, japaneseBracket z ^ 8 * ‖f z‖ ≤ C) →
        ∀ x v, ENNReal.ofReal (f (x,v)) ≤ D * (g x * g v) := by
  let w (v : Pos) : ℝ := ((1 + ‖v‖^2)^2)⁻¹
  have hw (v) : 0 ≤ w v := by unfold w; positivity
  have hw₁ (v) : w v ≤ 1 := by
    unfold w
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg ‖v‖)))
  have hw_int : Integrable w volume := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := Pos)
      (μ := (volume : Measure Pos)) (r := 4) (by rw [finrank_euclideanSpace_fin]; norm_num)
    convert h using 1
    ext v
    unfold w
    rw [show -(4 : ℝ)/2 = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]
  have hw_meas : Measurable w := by
    unfold w
    fun_prop
  let B := 1 + ∫ v, w v
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (integral_nonneg hw)
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  let g (v : Pos) := ENNReal.ofReal (w v / B)
  have hg_int : Integrable (fun v => w v / B) volume := hw_int.div_const B
  have hg₀ (v) : 0 ≤ w v / B := div_nonneg (hw v) hB.le
  refine ⟨ENNReal.ofReal (C * B^2),g,ENNReal.ofReal_lt_top,
    (hw_meas.div_const B).ennreal_ofReal,?_,?_,?_⟩
  · intro v
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hB).mpr ((hw₁ v).trans hB₁))
  · unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg₀),
      integral_div, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hB).mpr (by unfold B; linarith))
  · intro f hp hdecay x v
    have hd := hdecay (x,v)
    rw [Real.norm_of_nonneg (hp (x,v)).le] at hd
    have hbr : ((1 + ‖x‖^2)*(1 + ‖v‖^2))^2 ≤ japaneseBracket (x,v)^8 := by
      rw [show (8 : ℕ) = 2*4 by norm_num, pow_mul, japaneseBracket_sq]
      unfold phaseNormSq
      dsimp only
      rw [show (4 : ℕ) = 2*2 by norm_num, pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [sq_nonneg (‖x‖^2), sq_nonneg (‖v‖^2),
        mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖v‖)]
    have hprod : ((1 + ‖x‖^2)*(1 + ‖v‖^2))^2 * f (x,v) ≤ C :=
      (mul_le_mul_of_nonneg_right hbr (hp (x,v)).le).trans hd
    have hbound : f (x,v) ≤ C * (w x * w v) := by
      have hp : 0 < ((1 + ‖x‖^2)*(1 + ‖v‖^2))^2 := by positivity
      calc
        _ ≤ C / ((1 + ‖x‖^2)*(1 + ‖v‖^2))^2 := (le_div_iff₀ hp).mpr (by linarith only [hprod])
        _ = _ := by unfold w; rw [mul_pow, div_eq_mul_inv, mul_inv]
    unfold g
    rw [← ENNReal.ofReal_mul (hg₀ x), ← ENNReal.ofReal_mul (by positivity : 0 ≤ C*B^2)]
    apply ENNReal.ofReal_le_ofReal
    convert hbound using 1
    field_simp

end RieszChaos.ProofsB
