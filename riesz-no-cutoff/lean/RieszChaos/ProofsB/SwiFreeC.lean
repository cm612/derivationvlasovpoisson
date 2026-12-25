module

public import RieszChaos.ProofsB.SwiFree
public import RieszChaos.ProofsB.SwiGradC

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Characteristic derivative of the cutoff, `m |D₀C| ≤ K S (1 + m²|g|/B + m|g|/ρ)`
(TeX 1508–1514; `g = E(x_i) - E(x_k)` enters through the velocity difference). -/
theorem swi_cutoff_char_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y W g : Pos), ∃ D : ℝ,
      HasDerivAt (fun s : ℝ => smoothExtend χ ((1 / 4 : ℝ) *
        switchMinimum row N (Y + s • W) (W + s • g))) D 0 ∧
      signm row N * |D| ≤ K * (if switchMinimum row N Y W ≤ 8 then 1 else 0) *
        (1 + signm row N ^ 2 * ‖g‖ / predictionRadius row N (signB row N) W +
          signm row N * ‖g‖ / predictionRho row N (signB row N) W) := by
  have hθ1 := swi_theta_le_one row hrow hN
  have hp := swi_predictionP_nonneg row hrow
  have hl : 0 < signB row N := swi_signB_pos row hN
  have hm : 0 < signm row N := swi_m_pos row hN
  obtain ⟨M0, hM0, hbd⟩ := swi_se_deriv_bound hχ
  refine ⟨(M0 / 4) * (18 * (1 + |predictionP row|)), by positivity, fun Y W g => ?_⟩
  obtain ⟨DF, hDF, hDFb⟩ := swi_minimum_char_deriv row hN hθ1 Y W g
  have harg : HasDerivAt (fun s : ℝ => (1 / 4 : ℝ) * switchMinimum row N (Y + s • W) (W + s • g))
      ((1 / 4 : ℝ) * DF) 0 := hDF.const_mul (1 / 4 : ℝ)
  have hse : HasDerivAt (smoothExtend χ)
      (deriv (smoothExtend χ) ((1 / 4 : ℝ) * switchMinimum row N (Y + (0 : ℝ) • W) (W + (0 : ℝ) • g)))
      ((1 / 4 : ℝ) * switchMinimum row N (Y + (0 : ℝ) • W) (W + (0 : ℝ) • g)) :=
    ((contDiff_smoothExtend hχ).differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp := hse.comp 0 harg
  refine ⟨_, hcomp, ?_⟩
  simp only [zero_smul, add_zero] at hcomp ⊢
  by_cases hS : switchMinimum row N Y W ≤ 8
  · rw [if_pos hS]
    have hτ := swi_minimizer_le_on_support row hN Y W hS
    have he := swi_e_sq_le_of_le row hN Y W hS
    set τ := switchMinimizer row N Y W with hτdef
    set e := Y + τ • W with hedef
    set B := predictionRadius row N (signB row N) W with hBdef
    set ρ := predictionRho row N (signB row N) W with hρdef
    set a := ‖g‖ with hadef
    set E := ‖e‖ with hEdef
    have hB : 0 < B := predictionRadius_pos row hN hl W
    have hρ : 0 < ρ := predictionRho_pos row N _ W (predictionTheta_pos row hN hl)
    have hE0 : 0 ≤ E := norm_nonneg e
    have ha0 : 0 ≤ a := norm_nonneg g
    have hE3 : E ≤ 3 * B := by nlinarith
    have hτ0 : 0 ≤ |τ| := abs_nonneg τ
    have hc0 : 2 * |τ| / signm row N ^ 2 = |2 * τ / signm row N ^ 2| := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity : (0:ℝ) < signm row N ^ 2)]
    -- bound on |DF|
    have hDF' : |DF| ≤ 2 * |τ| / signm row N ^ 2 + (2 * |τ| * E * a / B ^ 2 + 2 * |predictionP row| * E ^ 2 * a / (ρ * B ^ 2)) := by
      have h4 : DF = (DF + 2 * τ / signm row N ^ 2) + -(2 * τ / signm row N ^ 2) := by ring
      have h5 : |2 * τ / signm row N ^ 2| = 2 * |τ| / signm row N ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by positivity : (0:ℝ) < signm row N ^ 2)]
      have hq := hDFb
      calc |DF| = |(DF + 2 * τ / signm row N ^ 2) + -(2 * τ / signm row N ^ 2)| := by rw [← h4]
        _ ≤ |DF + 2 * τ / signm row N ^ 2| + |-(2 * τ / signm row N ^ 2)| := abs_add_le _ _
        _ ≤ _ := by rw [abs_neg, h5]; linarith [hq]
    have hdv := hbd ((1 / 4 : ℝ) * switchMinimum row N Y W)
    have hp0 := abs_nonneg (predictionP row)
    have hm1 : signm row N * (2 * |τ| / signm row N ^ 2) ≤ 6 := by
      rw [show signm row N * (2 * |τ| / signm row N ^ 2) = 2 * |τ| / signm row N by
        field_simp]
      rw [div_le_iff₀ hm]
      nlinarith
    have k1 : 2 * |τ| * E * a / B ^ 2 ≤ 18 * signm row N * a / B := by
      have hE' : E / B ≤ 3 := by rw [div_le_iff₀ hB]; linarith
      have hτa : 2 * |τ| * a / B ≤ 6 * signm row N * a / B := by
        apply div_le_div_of_nonneg_right _ hB.le
        nlinarith [mul_le_mul_of_nonneg_right hτ ha0]
      have heq : 2 * |τ| * E * a / B ^ 2 = (2 * |τ| * a / B) * (E / B) := by
        field_simp
      have hfin : (2 * |τ| * a / B) * (E / B) ≤ (6 * signm row N * a / B) * 3 :=
        mul_le_mul hτa hE' (div_nonneg (by positivity) hB.le) (by positivity)
      rw [heq]
      calc (2 * |τ| * a / B) * (E / B) ≤ (6 * signm row N * a / B) * 3 := hfin
        _ = 18 * signm row N * a / B := by ring
    have k2 : 2 * |predictionP row| * E ^ 2 * a / (ρ * B ^ 2) ≤ 18 * |predictionP row| * a / ρ := by
      have hE2 : E ^ 2 / B ^ 2 ≤ 9 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have heq : 2 * |predictionP row| * E ^ 2 * a / (ρ * B ^ 2) =
          (2 * |predictionP row| * a / ρ) * (E ^ 2 / B ^ 2) := by
        field_simp
      rw [heq]
      calc (2 * |predictionP row| * a / ρ) * (E ^ 2 / B ^ 2)
          ≤ (2 * |predictionP row| * a / ρ) * 9 :=
            mul_le_mul_of_nonneg_left hE2 (by positivity)
        _ = 18 * |predictionP row| * a / ρ := by ring
    have hmDF : signm row N * |DF| ≤ signm row N *
        (2 * |τ| / signm row N ^ 2 + (2 * |τ| * E * a / B ^ 2 + 2 * |predictionP row| * E ^ 2 * a / (ρ * B ^ 2))) :=
      mul_le_mul_of_nonneg_left hDF' hm.le
    have hX1 : signm row N * a / ρ ≤ 1 + signm row N ^ 2 * a / B + signm row N * a / ρ := by
      have : 0 ≤ signm row N ^ 2 * a / B := by positivity
      linarith
    have hmain : signm row N * |DF| ≤ 18 * (1 + |predictionP row|) *
        (1 + signm row N ^ 2 * a / B + signm row N * a / ρ) := by
      have hsplit : signm row N * (2 * |τ| / signm row N ^ 2 + (2 * |τ| * E * a / B ^ 2 + 2 * |predictionP row| * E ^ 2 * a / (ρ * B ^ 2)))
          = signm row N * (2 * |τ| / signm row N ^ 2) + signm row N * (2 * |τ| * E * a / B ^ 2) +
            signm row N * (2 * |predictionP row| * E ^ 2 * a / (ρ * B ^ 2)) := by ring
      have hk1' : signm row N * (2 * |τ| * E * a / B ^ 2) ≤ signm row N * (18 * signm row N * a / B) :=
        mul_le_mul_of_nonneg_left k1 hm.le
      have hk2' : signm row N * (2 * |predictionP row| * E ^ 2 * a / (ρ * B ^ 2)) ≤
          signm row N * (18 * |predictionP row| * a / ρ) :=
        mul_le_mul_of_nonneg_left k2 hm.le
      have hfin1 : signm row N * (18 * signm row N * a / B) = 18 * (signm row N ^ 2 * a / B) := by ring
      have hfin2 : signm row N * (18 * |predictionP row| * a / ρ) = 18 * |predictionP row| * (signm row N * a / ρ) := by ring
      have hpX : |predictionP row| * (signm row N * a / ρ) ≤ |predictionP row| * (1 + signm row N ^ 2 * a / B + signm row N * a / ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0
      have hexp : 18 * (1 + |predictionP row|) *
          (1 + signm row N ^ 2 * a / B + signm row N * a / ρ) =
          18 * (1 + signm row N ^ 2 * a / B + signm row N * a / ρ) +
            18 * (|predictionP row| * (1 + signm row N ^ 2 * a / B + signm row N * a / ρ)) := by ring
      rw [hexp]
      have hsum := add_le_add (add_le_add hm1 hk1') hk2'
      rw [hfin1, hfin2] at hsum
      rw [hsplit] at hmDF
      have hX0 : 0 ≤ signm row N * a / ρ := by positivity
      have hpX0 : |predictionP row| * (signm row N * a / ρ) ≤
          |predictionP row| * (1 + signm row N ^ 2 * a / B + signm row N * a / ρ) := hpX
      have h18 : (6 : ℝ) + 18 * (signm row N ^ 2 * a / B) + 18 * (|predictionP row| * (signm row N * a / ρ)) ≤
          18 * (1 + signm row N ^ 2 * a / B + signm row N * a / ρ) +
            18 * (|predictionP row| * (1 + signm row N ^ 2 * a / B + signm row N * a / ρ)) := by
        nlinarith [hpX0, hX0]
      linarith [hmDF, hsum, h18]
    have hdvM := mul_le_mul_of_nonneg_right hdv (show (0:ℝ) ≤ 1 / 4 * |DF| by positivity)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
    calc signm row N * (|deriv (smoothExtend χ) ((1 / 4 : ℝ) * switchMinimum row N Y W)| * (1 / 4 * |DF|))
        ≤ signm row N * (M0 * (1 / 4 * |DF|)) := mul_le_mul_of_nonneg_left hdvM hm.le
      _ = (M0 / 4) * (signm row N * |DF|) := by ring
      _ ≤ (M0 / 4) * (18 * (1 + |predictionP row|) * (1 + signm row N ^ 2 * a / B + signm row N * a / ρ)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (M0 / 4) * (18 * (1 + |predictionP row|)) * 1 *
          (1 + signm row N ^ 2 * a / B + signm row N * a / ρ) := by ring
  · rw [if_neg hS]
    have hF2 : (2 : ℝ) ≤ (1 / 4 : ℝ) * switchMinimum row N Y W := by
      have := not_le.mp hS
      linarith
    rw [swi_se_deriv_of_two_le hχ hF2]
    simp

end RieszChaos.ProofsB
