module

public import RieszChaos.Proofs.PulledBackContinuity2
public import RieszChaos.ProofsB.UniformSchurIntegrable
public import RieszChaos.Setting.C2Linearised

/-!
# Uniform Schur bounds for the pulled-back linearised kernel

Combines the far/near splitting of `Proofs/PulledBackContinuity2.lean` with
`pr_near_row_col` to get one row/column bound uniform over all times in
`profileTimeInterval T`. Together with `integrable_time_schur_mul`, this
discharges the joint-integrability hypothesis of the time-integral kernel
bridge from `C2Profile`, `IsRieszExponent` and the Vlasov frame alone
(global joint measurability of the kernel remains a separate hypothesis in
`UniformSchurIntegrable`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform row and column Schur bounds for the pulled-back kernel over the
whole profile time interval. -/
theorem pulledBackKernel_uniform_schur (hbase : C2Profile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ENNReal, C < ⊤ ∧
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
          ∫⁻ z', ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C ∧
        ∀ z' : Phase,
          ∫⁻ z, ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C := by
  obtain ⟨χ, hχ⟩ := pr_cutoff_exists
  have hR : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨M, hM0, hM⟩ := pr_farK_bound hbase hα hχ hR
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase
  obtain ⟨Kc, hKcT, hcst⟩ := pr_phase_spatial hbase
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    hbase.isProbabilityMeasure_vlasovMeasure_zero
  have hfr : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hball_int : IntegrableOn (rieszKernel α) (Metric.ball (0 : Pos) (3 : ℝ)) volume := by
    refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
      (f := rieszKernel α) (C := 1) (α := α) (r := (3 : ℝ)) ?_ ?_ ?_ ?_
    · rw [hfr]
      norm_num
    · rw [hfr]
      exact hα.lt_three
    · refine Filter.Eventually.of_forall fun u => ?_
      simpa using pr_norm_riesz_le hα u
    · exact (pr_rieszKernel_measurable α).aestronglyMeasurable
  have htail_fin : pr_tailN α 1 < ⊤ := by
    unfold pr_tailN
    have hint_norm : IntegrableOn (fun x : Pos => ‖rieszKernel α x‖)
        (Metric.ball (0 : Pos) (3 : ℝ)) volume := hball_int.norm
    have hsub : Metric.closedBall (0 : Pos) (2 * (1 : ℝ)) ⊆ Metric.ball (0 : Pos) (3 : ℝ) :=
      Metric.closedBall_subset_ball (by norm_num)
    refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
    simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
      (IntegrableOn.setLIntegral_lt_top hint_norm)
  let C : ENNReal := ENNReal.ofReal M + ENNReal.ofReal B * Kc * pr_tailN α 1
  have hCfin : C < ⊤ := by
    refine ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ?_⟩
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKcT) htail_fin
  refine ⟨C, hCfin, fun t ht => ?_⟩
  -- measurability of the fixed-time kernel and of its far part
  have hΦ : Measurable (Φ t 0) := (hframe.pushes_measure t ht).measurable
  have hKm : Measurable (Function.uncurry (pulledBackKernel α f Φ t)) :=
    pr_uncurry_comp_measurable (K := linearisedKernel α f t)
      (pr_linK_measurable hbase ht) hΦ
  have hKfar_m : Measurable (Function.uncurry (pr_farK α f Φ χ 1 t)) :=
    (pr_farK_continuous hbase hα hframe hχ hR ht).measurable
  have hfar_bound : ∀ z z' : Phase, ‖pr_farK α f Φ χ 1 t z z'‖ ≤ M :=
    fun z z' => hM t ht z z'
  have hnear := pr_near_row_col hα hframe hχ hR hB0 hB hcst ht
  intro z
  constructor
  · have hK_z : Measurable (fun z' : Phase => pulledBackKernel α f Φ t z z') :=
      Measurable.of_uncurry_left hKm (x := z)
    have hFar_z : Measurable (fun z' : Phase => pr_farK α f Φ χ 1 t z z') :=
      Measurable.of_uncurry_left hKfar_m (x := z)
    have hNear_z : Measurable (fun z' : Phase =>
        pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z') :=
      hK_z.sub hFar_z
    have hsplit : ∀ z' : Phase, pulledBackKernel α f Φ t z z' =
        (pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z') +
          pr_farK α f Φ χ 1 t z z' := fun z' => by abel
    calc ∫⁻ z', ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0)
        = ∫⁻ z', ‖(pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z') +
              pr_farK α f Φ χ 1 t z z'‖ₑ ∂(vlasovMeasure f 0) := by
            apply lintegral_congr; intro z'; exact congrArg (fun x => ‖x‖ₑ) (hsplit z')
      _ ≤ ∫⁻ z', (‖pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z'‖ₑ +
              ‖pr_farK α f Φ χ 1 t z z'‖ₑ) ∂(vlasovMeasure f 0) :=
            lintegral_mono fun z' => eNorm_add_le _ _
      _ = (∫⁻ z', ‖pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z'‖ₑ
              ∂(vlasovMeasure f 0)) +
            ∫⁻ z', ‖pr_farK α f Φ χ 1 t z z'‖ₑ ∂(vlasovMeasure f 0) := by
            rw [lintegral_add_left hNear_z.eNorm]
      _ ≤ (ENNReal.ofReal B * Kc * pr_tailN α 1) +
            ENNReal.ofReal M := by
            refine add_le_add ?_ ?_
            · simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using hnear.1 z
            calc ∫⁻ z', ‖pr_farK α f Φ χ 1 t z z'‖ₑ ∂(vlasovMeasure f 0)
                ≤ ∫⁻ _z', ENNReal.ofReal M ∂(vlasovMeasure f 0) :=
                  lintegral_mono fun z' => by
                    rw [Real.eNorm_eq_ofReal_abs]
                    exact ENNReal.ofReal_le_ofReal (by
                      have := hfar_bound z z'
                      rwa [Real.norm_eq_abs] at this)
              _ = ENNReal.ofReal M := by
                  rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal B * Kc * pr_tailN α 1 := by
            rw [add_comm]
  · intro z'
    have hK_z' : Measurable (fun z : Phase => pulledBackKernel α f Φ t z z') :=
      Measurable.of_uncurry_right hKm (y := z')
    have hFar_z' : Measurable (fun z : Phase => pr_farK α f Φ χ 1 t z z') :=
      Measurable.of_uncurry_right hKfar_m (y := z')
    have hNear_z' : Measurable (fun z : Phase =>
        pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z') :=
      hK_z'.sub hFar_z'
    have hsplit : ∀ z : Phase, pulledBackKernel α f Φ t z z' =
        (pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z') +
          pr_farK α f Φ χ 1 t z z' := fun z => by abel
    calc ∫⁻ z, ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0)
        = ∫⁻ z, ‖(pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z') +
              pr_farK α f Φ χ 1 t z z'‖ₑ ∂(vlasovMeasure f 0) := by
            apply lintegral_congr; intro z; exact congrArg (fun x => ‖x‖ₑ) (hsplit z)
      _ ≤ ∫⁻ z, (‖pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z'‖ₑ +
              ‖pr_farK α f Φ χ 1 t z z'‖ₑ) ∂(vlasovMeasure f 0) :=
            lintegral_mono fun z => eNorm_add_le _ _
      _ = (∫⁻ z, ‖pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ 1 t z z'‖ₑ
              ∂(vlasovMeasure f 0)) +
            ∫⁻ z, ‖pr_farK α f Φ χ 1 t z z'‖ₑ ∂(vlasovMeasure f 0) := by
            rw [lintegral_add_left hNear_z'.eNorm]
      _ ≤ (ENNReal.ofReal B * Kc * pr_tailN α 1) +
            ENNReal.ofReal M := by
            refine add_le_add ?_ ?_
            · simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using hnear.2 z'
            calc ∫⁻ z, ‖pr_farK α f Φ χ 1 t z z'‖ₑ ∂(vlasovMeasure f 0)
                ≤ ∫⁻ _z, ENNReal.ofReal M ∂(vlasovMeasure f 0) :=
                  lintegral_mono fun z => by
                    rw [Real.eNorm_eq_ofReal_abs]
                    exact ENNReal.ofReal_le_ofReal (by
                      have := hfar_bound z z'
                      rwa [Real.norm_eq_abs] at this)
              _ = ENNReal.ofReal M := by
                  rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal B * Kc * pr_tailN α 1 := by
            rw [add_comm]

end RieszChaos.ProofsB
