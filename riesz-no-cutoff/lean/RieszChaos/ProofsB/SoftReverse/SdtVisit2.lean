module

public import RieszChaos.ProofsB.SoftReverse.SdtVisit1
public import RieszChaos.ProofsB.SoftVisitBounds

/-! # The two-time Lebesgue visit bound (prefix `sdt_`)

For a continuous map `Ψ : Phase → Phase` with a first order expansion of the position at equal
positions, the Lebesgue volume of `{w | ‖x₀ - pos w‖ ≤ a ∧ ‖x₁ - pos (Ψ w)‖ ≤ b}` is
`≤ 64 V² a³ b³ / |Δ|³`, where `V = vol(unit ball of Pos)`.  This is the argument of
`svb_volume_visit_set_two_radius`, with the frame replaced by continuity. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- Two-radius volume bound for a continuous `Ψ` with an expansion of its position. -/
lemma sdt_vol_visit_two {Ψ : Phase → Phase} (hΨ : Continuous Ψ) {Δ L : ℝ} (hΔ : Δ ≠ 0)
    (hL0 : 0 ≤ L) (hLΔ : L * |Δ| ^ 2 ≤ 1)
    (hT : ∀ x v₁ v₂ : Pos,
      ‖position (Ψ (x, v₁)) - position (Ψ (x, v₂)) - Δ • (v₁ - v₂)‖ ≤
        (L / 2) * |Δ| ^ 3 * ‖v₁ - v₂‖)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ x₁ : Pos) :
    (volume : Measure Phase) {w : Phase | ‖x₀ - position w‖ ≤ a ∧ ‖x₁ - position (Ψ w)‖ ≤ b}
      ≤ ENNReal.ofReal (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
        (a ^ 3 * b ^ 3 / |Δ| ^ 3)) := by
  have hsabs : 0 < |Δ| := abs_pos.mpr hΔ
  set B : Set Phase := {w : Phase | ‖x₀ - position w‖ ≤ a ∧ ‖x₁ - position (Ψ w)‖ ≤ b} with hB
  have hmeas1 : Measurable (fun w : Phase => ‖x₀ - position w‖) :=
    (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable
  have hmeas2 : Measurable (fun w : Phase => ‖x₁ - position (Ψ w)‖) :=
    (continuous_norm.comp (continuous_const.sub (continuous_fst.comp hΨ))).measurable
  have hBmeas : MeasurableSet B :=
    (hmeas1 (measurableSet_Iic)).inter (hmeas2 (measurableSet_Iic))
  have hvolB : (volume : Measure Phase) B =
      ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := by
    rw [show (volume : Measure Phase) = (volume : Measure Pos).prod (volume : Measure Pos) from rfl]
    exact Measure.prod_apply hBmeas
  set V : ℝ := ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal with hVdef
  have hUfin : (volume : Measure Pos) (Metric.ball (0 : Pos) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hUeq : ENNReal.ofReal V = (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    rw [hVdef, ENNReal.ofReal_toReal hUfin]
  set Vb : ℝ≥0∞ :=
    ENNReal.ofReal ((4 * b / |Δ|) ^ (3 : ℕ)) *
      (volume : Measure Pos) (Metric.ball (0 : Pos) 1) with hVb
  have hsec : ∀ x : Pos,
      (volume : Measure Pos) (Prod.mk x ⁻¹' B) ≤
        (Metric.closedBall x₀ a).indicator (fun _ => Vb) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ a
    · rw [Set.indicator_of_mem hx]
      have hsub : Prod.mk x ⁻¹' B ⊆ {v : Pos | ‖position (Ψ (x, v)) - x₁‖ ≤ b} := by
        intro v hv
        show ‖position (Ψ (x, v)) - x₁‖ ≤ b
        rw [norm_sub_rev]
        exact hv.2
      refine (measure_mono hsub).trans ?_
      have h := svb_volume_preimage_closedBall_le (F := fun v : Pos => position (Ψ (x, v)))
        (s := Δ) (L := L) (a := b) (y := x₁) hΔ hb.le hL0 hLΔ
        (fun v₁ v₂ => hT x v₁ v₂)
      simpa [Vb] using h
    · rw [Set.indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' B = ∅ := by
        ext v
        simp only [hB, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hcond _
        apply hx
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hcond
      rw [hempty, measure_empty]
  have hmono : ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) ≤
      ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x ∂(volume : Measure Pos) :=
    lintegral_mono hsec
  have hind : ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x
        ∂(volume : Measure Pos) = Vb * (volume : Measure Pos) (Metric.closedBall x₀ a) :=
    lintegral_indicator_const (measurableSet_closedBall) Vb
  have hcl : (volume : Measure Pos) (Metric.closedBall x₀ a) =
      ENNReal.ofReal (a ^ (3 : ℕ)) * (volume : Measure Pos) (Metric.ball (0 : Pos) 1) := by
    have h := Measure.addHaar_closedBall (volume : Measure Pos) x₀ ha.le
    rw [finrank_euclideanSpace_fin] at h
    exact h
  have hfinal : (volume : Measure Phase) B ≤
      ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / |Δ| ^ 3)) := by
    calc (volume : Measure Phase) B
        = ∫⁻ x : Pos, (volume : Measure Pos) (Prod.mk x ⁻¹' B) ∂(volume : Measure Pos) := hvolB
      _ ≤ ∫⁻ x : Pos, (Metric.closedBall x₀ a).indicator (fun _ => Vb) x
            ∂(volume : Measure Pos) := hmono
      _ = Vb * (volume : Measure Pos) (Metric.closedBall x₀ a) := hind
      _ = (ENNReal.ofReal ((4 * b / |Δ|) ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) *
          (ENNReal.ofReal (a ^ (3 : ℕ)) *
            (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) := by rw [hcl]
      _ = ENNReal.ofReal ((4 * b / |Δ|) ^ (3 : ℕ)) * ENNReal.ofReal V *
          (ENNReal.ofReal (a ^ (3 : ℕ)) * ENNReal.ofReal V) := by rw [hUeq]
      _ = ENNReal.ofReal (((4 * b / |Δ|) ^ (3 : ℕ) * V) * (a ^ (3 : ℕ) * V)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (64 * V ^ 2 * (a ^ 3 * b ^ 3 / |Δ| ^ 3)) := by
          congr 1
          have hne : |Δ| ≠ 0 := hsabs.ne'
          field_simp
          ring
  exact hfinal

end RieszChaos.ProofsB
