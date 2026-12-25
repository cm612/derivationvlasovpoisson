module

public import ChaosF.Section7.Proofs.HatTestsCoarseCylinder
public import ChaosF.Section7.Proofs.ArrProbeIndependent
public import ChaosF.Section7.Proofs.ArrVisitBallMean

/-! # Coarse visit cylinders with a measurable restriction on the receiver -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7 Classical
open scoped ENNReal

/-- Restricting the first endpoint to a measurable region costs its
hatted one-mark probability, before tensorizing. -/
theorem hat_tests_local_coarse_product {F : Pred} {N n : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hpad : scTau N ≤ pad / 2) (hsmall : Cf*scTau N^2 ≤ 1/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (A : ℝ) (hA : 0 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • RepulsiveChaos.markLaw F.E.f s)
    (U : ℝ) (hU : 0 < U) (hdrop : 2*Cf*scTau N ≤ U)
    (hsize : 20*scRf N ≤ scTau N*(5*U))
    (M : Fin n → Fin 2 → Fin N) (hM : Function.Injective (Function.uncurry M))
    (V : Set Phase) (hV : MeasurableSet V) :
    (Measure.pi fun _ : Fin N => μ) {Zh | ∀ e, Zh (M e 0) ∈ V ∧ hatCoarsePair F N s U (Zh (M e 0)) (Zh (M e 1))} ≤
      (ENNReal.ofReal ((216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)
        *20^2*5^4) * (scTau N*scRf N^2*U^4)) * μ V)^n := by
  let S := {w : Fin 2 → Phase | w 0 ∈ V ∧ hatCoarsePair F N s U (w 0) (w 1)}
  have hp : MeasurableSet {w : Fin 2 → Phase | hatCoarsePair F N s U (w 0) (w 1)} := by
    change MeasurableSet ((fun w : Fin 2 → Phase => (w 0,w 1)) ⁻¹'
      {p : Phase × Phase | hatCoarsePair F N s U p.1 p.2})
    exact ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
      (hat_tests_coarse_cylinder_meas s P Bs T pad Cf cf h U)
  have hS : MeasurableSet S := (measurable_pi_apply 0 hV).inter hp
  change (Measure.pi fun _ : Fin N => μ) {Zh | ∀ e, (fun r => Zh (M e r)) ∈ S} ≤ _
  rw [arr_coarse_family (n := 0) μ S hS M hM]
  exact pow_le_pow_left (arr_visit_fin_two μ (hatCoarsePair F N s U) _ V hV hp
    (hat_tests_pair_coarse_mean s P Bs T pad Cf cf h hpad hsmall μ A hA hμ U hU hdrop hsize)) n

/-- Union of launch balls on the hatted one-mark law. This is the
only additional input for the localized receiver restriction. -/
theorem hat_tests_hat_ball_union {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (μ : Measure Phase) (A : ℝ) (hA : 0 ≤ A)
    (hμ : μ ≤ ENNReal.ofReal A • RepulsiveChaos.markLaw F.E.f s)
    (X : Finset Pos) (r : ℝ) (hr : 0 ≤ r) :
    μ {w | ∃ x ∈ X, ‖w.1-x‖ ≤ r} ≤ ENNReal.ofReal (X.card*A*coarseMassK Cf cf*r^3) := by
  have hs : s ∈ paddedWindow F.E.T pad := by
    exact ⟨by linarith [h.ok.start,h.mem.1,h.env.data.pad_pos],
      by linarith [h.ok.stop,h.mem.2,h.env.data.pad_pos]⟩
  have hC := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
  rw [show {w : Phase | ∃ x ∈ X, ‖w.1-x‖ ≤ r} = ⋃ x ∈ X, {w | ‖w.1-x‖ ≤ r} by ext; simp]
  calc
    _ ≤ ∑ x ∈ X, μ {w | ‖w.1-x‖ ≤ r} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ X, ENNReal.ofReal (A*coarseMassK Cf cf*r^3) := by
      apply Finset.sum_le_sum
      intro x _
      refine (hμ _).trans ?_
      rw [Measure.smul_apply,smul_eq_mul, mul_assoc, ENNReal.ofReal_mul hA]
      exact mul_le_mul' le_rfl (arr_visit_first_mark_ball h.env.data hs x hr)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

end ChaosF.Proofs
