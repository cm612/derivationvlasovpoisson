module
public import ThermalChaos.Setting.Geometry

/-! Gate E2b, block T, package FN-1: the borderline radial integral `∫_{|x|<a} |x|^{-3} dx = ∞` on
`Pos = ℝ³` (plan lemma `gd_radial_divergence`, E-PROOFS-MAIN section 1.5).

Route: with `B n = ball 0 (a 2^{-n})` and `ρ = a 2^{-n}`, the shell `B n \ B (n+1)` has volume
`(7/8) vol(B 1) ρ³`, and `|x|^{-3} ≥ ρ^{-3}` on it, so each shell contributes at least the constant
`c = ofReal (7/8 · vol(B 1))`.  Splitting `∫_{B n} = ∫_{shell n} + ∫_{B (n+1)}` gives `∫_{B 0} ≥ n c` for all
`n`, hence `∫_{B 0} = ⊤`.  No polar coordinates, no series of disjoint sets. -/

@[expose] public section
namespace ThermalChaos.FinalProofs
open MeasureTheory Set Metric
open scoped ENNReal

/-- Volume of a ball of radius `r > 0` in `Pos`: `vol(B_r) = r³ vol(B_1)`. -/
theorem gd_ball_volume (r : ℝ) (hr : 0 < r) :
    volume (Metric.ball (0 : Pos) r) =
      ENNReal.ofReal (r ^ 3 * (volume (Metric.ball (0 : Pos) 1)).toReal) := by
  rw [Measure.addHaar_ball_of_pos _ (0 : Pos) hr, finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- `t^(-3) = (t^3)⁻¹` for `t > 0`. -/
theorem gd_rpow_neg_three (t : ℝ) (ht : 0 < t) : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]

/-- The radial divergence: `∫_{|x|<a} |x|^{-3} dx = ∞` in `ℝ³`, for every `a > 0`. -/
theorem gd_radial_divergence (a : ℝ) (ha : 0 < a) :
    ∫⁻ x in Metric.ball (0 : Pos) a, ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) = ⊤ := by
  set W : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hWdef
  have hW : 0 < W :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Pos) one_pos).ne' measure_ball_lt_top.ne
  set r : ℕ → ℝ := fun n => a * (1 / 2) ^ n with hr
  have hrpos : ∀ n, 0 < r n := fun n => by simp only [hr]; positivity
  have hrsucc : ∀ n, r (n + 1) = r n / 2 := fun n => by simp only [hr]; ring
  set B : ℕ → Set Pos := fun n => Metric.ball (0 : Pos) (r n) with hB
  have hsub : ∀ n, B (n + 1) ⊆ B n := fun n => by
    apply Metric.ball_subset_ball
    rw [hrsucc]
    linarith [hrpos n]
  have hmeasf : Measurable (fun x : Pos => ENNReal.ofReal (‖x‖ ^ (-3 : ℝ))) := by
    fun_prop
  set c : ℝ≥0∞ := ENNReal.ofReal (7 / 8 * W) with hc
  -- each dyadic shell contributes at least `c`
  have hshell : ∀ n, c ≤ ∫⁻ x in B n \ B (n + 1), ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) := by
    intro n
    set ρ := r n with hρ
    have hρpos : 0 < ρ := hrpos n
    have hlow : ∫⁻ _ in B n \ B (n + 1), ENNReal.ofReal ((ρ ^ 3)⁻¹) ≤
        ∫⁻ x in B n \ B (n + 1), ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) := by
      apply setLIntegral_mono hmeasf
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      have hxn : ‖x‖ < ρ := by simpa [hB, mem_ball_zero_iff] using hx1
      have hxh : ρ / 2 ≤ ‖x‖ := by
        have : ¬ ‖x‖ < r (n + 1) := by simpa [hB, mem_ball_zero_iff] using hx2
        rw [hrsucc] at this
        linarith [not_lt.mp this]
      have hxpos : 0 < ‖x‖ := by linarith
      apply ENNReal.ofReal_le_ofReal
      rw [gd_rpow_neg_three _ hxpos]
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ hxpos.le hxn.le 3
    have hval : ENNReal.ofReal ((ρ ^ 3)⁻¹) * volume (B n \ B (n + 1)) = c := by
      rw [measure_sdiff (hsub n) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
      have hB' : B n = Metric.ball (0 : Pos) ρ := rfl
      have hB2 : B (n + 1) = Metric.ball (0 : Pos) (ρ / 2) := by
        simp only [hB]; rw [hrsucc]
      rw [hB', hB2, gd_ball_volume ρ hρpos, gd_ball_volume (ρ / 2) (by positivity)]
      have hρ3 : (0 : ℝ) ≤ ρ ^ 3 * W := by positivity
      have h2 : (0 : ℝ) ≤ (ρ / 2) ^ 3 * W := by positivity
      rw [← hWdef, ← ENNReal.ofReal_sub _ h2, ← ENNReal.ofReal_mul (by positivity), hc]
      congr 1
      field_simp
      ring
    rw [setLIntegral_const] at hlow
    rw [hval] at hlow
    exact hlow
  -- splitting off the shell
  have hsplit : ∀ n, ∫⁻ x in B n, ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) =
      (∫⁻ x in B n \ B (n + 1), ENNReal.ofReal (‖x‖ ^ (-3 : ℝ))) +
        ∫⁻ x in B (n + 1), ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) := by
    intro n
    have hU : B n \ B (n + 1) ∪ B (n + 1) = B n := sdiff_union_of_subset (hsub n)
    conv_lhs => rw [← hU]
    exact lintegral_union measurableSet_ball disjoint_sdiff_left
  -- hence `∫_{B n} ≥ m c` for all `m`, uniformly in `n`
  have hind : ∀ m : ℕ, ∀ n : ℕ,
      (m : ℝ≥0∞) * c ≤ ∫⁻ x in B n, ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [hsplit n]
      calc ((m + 1 : ℕ) : ℝ≥0∞) * c = c + (m : ℝ≥0∞) * c := by push_cast; ring
        _ ≤ (∫⁻ x in B n \ B (n + 1), ENNReal.ofReal (‖x‖ ^ (-3 : ℝ))) +
              ∫⁻ x in B (n + 1), ENNReal.ofReal (‖x‖ ^ (-3 : ℝ)) :=
          add_le_add (hshell n) (ih (n + 1))
  have hB0 : B 0 = Metric.ball (0 : Pos) a := by simp [hB, hr]
  rw [← hB0]
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro R
  have hcpos : 0 < 7 / 8 * W := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((R : ℝ) / (7 / 8 * W))
  have hRm : (R : ℝ) < m * (7 / 8 * W) := by
    rwa [div_lt_iff₀ hcpos] at hm
  calc (R : ℝ≥0∞) = ENNReal.ofReal (R : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((m : ℝ) * (7 / 8 * W)) := ENNReal.ofReal_le_ofReal hRm.le
    _ = (m : ℝ≥0∞) * c := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, hc]
    _ ≤ _ := hind m 0

end ThermalChaos.FinalProofs
