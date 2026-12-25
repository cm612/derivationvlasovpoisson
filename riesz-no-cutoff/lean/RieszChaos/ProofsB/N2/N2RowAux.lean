module

public import RieszChaos.ProofsB.N2.N2CentringBound
public import RieszChaos.ProofsB.N2.N2Scales

/-!
# N2: auxiliary definitions for the row bounds

Packaging of the row `L¹` and `L²` bounds with integrability, and a criterion
for integrability of a time-integrated observable from a uniform bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Uniform `L¹` row and column bounds with genuine integrability. -/
def RowL1Bound (μ : Measure Phase) (F : Phase → Phase → Pos) (b : ℝ) : Prop :=
  (∀ w, Integrable (fun w' => ‖F w w'‖) μ) ∧
    (∀ w', Integrable (fun w => ‖F w w'‖) μ) ∧
      (∀ w, ∫ w', ‖F w w'‖ ∂μ ≤ b) ∧
        (∀ w', ∫ w, ‖F w w'‖ ∂μ ≤ b)

/-- Uniform `L²` row and column bounds with genuine integrability. -/
def RowL2Bound (μ : Measure Phase) (F : Phase → Phase → Pos) (b : ℝ) : Prop :=
  (∀ w, Integrable (fun w' => ‖F w w'‖ ^ 2) μ) ∧
    (∀ w', Integrable (fun w => ‖F w w'‖ ^ 2) μ) ∧
      (∀ w, Real.sqrt (∫ w', ‖F w w'‖ ^ 2 ∂μ) ≤ b) ∧
        (∀ w', Real.sqrt (∫ w, ‖F w w'‖ ^ 2 ∂μ) ≤ b)

/-- Integrability of a time-integrated observable from a uniform bound. -/
lemma integrable_timeIntegral_norm_le_of_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {f : ℝ → Phase → Pos} {φ : ℝ → ℝ} {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hφ_cont : Continuous φ)
    (hφ1 : ∀ u ∈ Set.Ioc (0:ℝ) L, |φ u| ≤ 1)
    (hmeas : AEStronglyMeasurable (fun q : ℝ × Phase => f q.1 q.2)
      ((volume.restrict (Set.Ioc 0 L)).prod μ))
    (hbound : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ x : Phase, ‖f u x‖ ≤ C) :
    Integrable (fun x : Phase => ‖∫ u in (0:ℝ)..L, φ u • f u x ∂volume‖) μ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hfac_cont : Continuous (fun q : ℝ × Phase => φ q.1) :=
    hφ_cont.comp continuous_fst
  have hvec : AEStronglyMeasurable (fun q : ℝ × Phase => φ q.1 • f q.1 q.2) (ν.prod μ) :=
    hfac_cont.measurable.aestronglyMeasurable.smul hmeas
  have hLHS_ae : AEStronglyMeasurable
      (fun x : Phase => ‖∫ u in (0:ℝ)..L, φ u • f u x ∂volume‖) μ := by
    have h := aeStronglyMeasurable_intervalIntegral (μ := μ) (f := fun u x => φ u • f u x)
      hL (by simpa [ν] using hvec)
    exact h.norm
  have hsec : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun u : ℝ => φ u • f u x) ν := by
    filter_upwards [hmeas.prodMk_right] with x hx
    exact (hφ_cont.measurable.comp measurable_id).aestronglyMeasurable.smul hx
  have hnu : ν.real Set.univ = L := by
    rw [measureReal_def]
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hL]
  have hae_point : ∀ᵐ x ∂μ, ‖∫ u in (0:ℝ)..L, φ u • f u x ∂volume‖ ≤ C * L := by
    filter_upwards [hsec] with x hx
    have hint_u : Integrable (fun u : ℝ => φ u • f u x) ν := by
      refine Integrable.of_bound hx C ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [norm_smul, Real.norm_eq_abs]
      calc |φ u| * ‖f u x‖ ≤ 1 * C :=
            mul_le_mul (hφ1 u hu) (hbound u hu x) (norm_nonneg _) zero_le_one
        _ = C := one_mul _
    rw [intervalIntegral.integral_of_le hL]
    change ‖∫ u : ℝ, φ u • f u x ∂ν‖ ≤ C * L
    calc ‖∫ u : ℝ, φ u • f u x ∂ν‖
        ≤ ∫ u : ℝ, ‖φ u • f u x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _u : ℝ, C ∂ν := by
          refine integral_mono_ae hint_u.norm (integrable_const C) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
            with u hu
          rw [norm_smul, Real.norm_eq_abs]
          calc |φ u| * ‖f u x‖ ≤ 1 * C :=
                mul_le_mul (hφ1 u hu) (hbound u hu x) (norm_nonneg _) zero_le_one
            _ = C := one_mul _
      _ = C * L := by
          rw [integral_const, hnu, smul_eq_mul, mul_comm]
  have hae_point' : ∀ᵐ x ∂μ, ‖‖∫ u in (0:ℝ)..L, φ u • f u x ∂volume‖‖ ≤ C * L := by
    filter_upwards [hae_point] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hx
  exact Integrable.of_bound hLHS_ae (C * L) hae_point'

end RieszChaos.N2
