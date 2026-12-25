module

public import ChaosF.Final.Proofs.ThpLoc1

/-! # Job T2, part 2: density bounds in the tail class

Replaces Part A `LocalClass.lean` (`IsLEClass.density_bounds`, `continuous_selfField`,
`selfField_bounds`, `continuous_fderiv_selfField`, `exists_flow`, `isLocalDatum_const`) and
`LocalIteration.lean` (`exists_leConstants`, `selfField_sub_le_of_flow_sub`, `of_tendstoUniformly`,
`exists_leFixedPoint`, `IsLEClass.isClassicalVPSolutionOn`, `IsLEClass.grad_log_bdd`,
`vp_local_existence_uniform`). All of these are stated for `IsLEClass`, so none can be imported;
only the statement-level helpers `clampLE` and `integrable_exp_neg_const_mul_norm` are imported. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology

/-- Density bounds in the tail class (replaces `IsLEClass.density_bounds`): `0 ≤ ρ_t ≤ Cκ A`,
`ρ_t` is integrable with unit mass, and `|ρ_t x - ρ_t y| ≤ (H₀ Cw + 2 Cκ A) |x - y|^α`,
`Cw = ∫ e^{-c|v|}`. -/
theorem IsLEClass'.density_bounds' {c : ℝ} (hc : 0 < c) :
    ∃ Cκ Cw : ℝ, 0 ≤ Cκ ∧ 0 ≤ Cw ∧ ∀ (δ A H₀ α : ℝ) (f : ℝ → Phase → ℝ),
      IsLEClass' δ A c H₀ α f → 0 < α → ∀ t,
      (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Cκ * A) ∧
      Integrable (spatialDensity f t) ∧ ∫ x, spatialDensity f t x = 1 ∧
      ∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤
        (H₀ * Cw + 2 * (Cκ * A)) * ‖x - y‖ ^ α := by
  obtain ⟨Cκ, hCκ, hint⟩ := integral_le_of_le_exp_tail hc
  refine ⟨Cκ, ∫ v : Pos, Real.exp (-(c * ‖v‖)), hCκ,
    integral_nonneg fun v => (Real.exp_pos _).le, fun δ A H₀ α f hf hα t => ?_⟩
  have hA : 0 < A := by
    have h1 := hf.pos 0 0
    have h2 := hf.le_exp 0 0
    have h3 := Real.exp_pos (-(c * max 0 (‖(0 : Phase).2‖ - 1)))
    exact (mul_pos_iff_of_pos_right h3).1 (h1.trans_le h2)
  have hH : 0 ≤ H₀ := hf.H₀_nonneg
  have hup : ∀ x, spatialDensity f t x ≤ Cκ * A := fun x => by
    have := hint A 1 (fun v => f t (x, v)) hA.le le_rfl (fun v => (hf.pos t _).le)
      (fun v => hf.le_exp t (x, v))
    simpa [spatialDensity] using this
  have hdens : ∀ x, 0 ≤ spatialDensity f t x := fun x => integral_nonneg fun v => (hf.pos t _).le
  -- slices are integrable (tail bound)
  have hsl : ∀ x, Integrable (fun v : Pos => f t (x, v)) := fun x => by
    refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hc).const_mul (A * Real.exp c))
      ?_ (Filter.Eventually.of_forall fun v => ?_)
    · have : Continuous fun v : Pos => f t (x, v) :=
        (hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      exact this.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (hf.pos t _)]
      refine (hf.le_exp t (x, v)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le
      have := le_max_right 0 (‖v‖ - 1)
      nlinarith
  have hi : Integrable (f t) (volume.prod volume) := hf.integrable t
  refine ⟨fun x => ⟨hdens x, hup x⟩, hi.integral_prod_left, ?_, ?_⟩
  · rw [← hf.integral_eq_one t]
    exact (integral_prod _ hi).symm
  · intro x y
    have hnorm : ∀ v : Pos, ‖((x, v) : Phase) - (y, v)‖ = ‖x - y‖ := fun v => by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have hdiff : spatialDensity f t x - spatialDensity f t y =
        ∫ v : Pos, (f t (x, v) - f t (y, v)) := by
      simp only [spatialDensity]
      exact (integral_sub (hsl x) (hsl y)).symm
    have hr : 0 ≤ ‖x - y‖ ^ α := by positivity
    rw [hdiff]
    rcases le_or_gt ‖x - y‖ 1 with h1 | h1
    · have hbd : ∀ v : Pos, ‖f t (x, v) - f t (y, v)‖ ≤
          (H₀ * ‖x - y‖ ^ α) * Real.exp (-(c * ‖v‖)) := by
        intro v
        have h := hf.holder t (x, v) (y, v) (by rw [hnorm v]; exact h1)
        rw [hnorm v] at h
        rw [Real.norm_eq_abs]
        calc |f t (x, v) - f t (y, v)| ≤ H₀ * Real.exp (-(c * ‖v‖)) * ‖x - y‖ ^ α := h
          _ = _ := by ring
      have hint2 := norm_integral_le_of_norm_le
        ((integrable_exp_neg_const_mul_norm hc).const_mul (H₀ * ‖x - y‖ ^ α))
        (Filter.Eventually.of_forall hbd)
      rw [integral_const_mul] at hint2
      rw [← Real.norm_eq_abs]
      refine hint2.trans ?_
      have hC : 0 ≤ 2 * (Cκ * A) * ‖x - y‖ ^ α := by
        have : 0 ≤ Cκ * A := mul_nonneg hCκ hA.le
        positivity
      nlinarith
    · rw [← hdiff]
      have hr1 : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow h1.le hα.le
      have hCA : 0 ≤ Cκ * A := mul_nonneg hCκ hA.le
      have hb : |spatialDensity f t x - spatialDensity f t y| ≤ 2 * (Cκ * A) := by
        rw [abs_le]
        constructor
        · linarith [hup x, hup y, hdens x, hdens y]
        · linarith [hup x, hup y, hdens x, hdens y]
      have hpos : 0 ≤ H₀ * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖x - y‖ ^ α := by
        have : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) :=
          integral_nonneg fun v => (Real.exp_pos _).le
        positivity
      have hdiff' : |spatialDensity f t x - spatialDensity f t y| ≤
          2 * (Cκ * A) * ‖x - y‖ ^ α := hb.trans (le_mul_of_one_le_right (by positivity) hr1)
      have hsum : (H₀ * (∫ v : Pos, Real.exp (-(c * ‖v‖))) + 2 * (Cκ * A)) * ‖x - y‖ ^ α =
          H₀ * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖x - y‖ ^ α + 2 * (Cκ * A) * ‖x - y‖ ^ α :=
        by ring
      rw [hsum]
      have := abs_nonneg (spatialDensity f t x - spatialDensity f t y)
      nlinarith

end CoulombCutoff.Thp
