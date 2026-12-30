module

public import RieszChaos.Infra.SecondChaos
public import RieszChaos.ProofsB.VarSup.CylinderDiagonal

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology ENNReal

/-- Finite-coordinate approximation of the nonzero spectral directions
extends to the corresponding second chaos. -/
theorem varSup_cylinder_chaos {Ω ι H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    {F : ι → Ω → ℝ} (hf : ∀ i, Measurable (F i))
    (hc : ∀ i, res.lam i ≠ 0 → VarSupApprox μ F (W (res.b i))) :
    VarSupApprox μ F (secondChaos res W μ) := by
  classical
  have hterm (i : res.ι) : VarSupApprox μ F (secondChaosTerm res W i) := by
    by_cases hi : res.lam i = 0
    · have he : secondChaosTerm res W i = fun _ => (0 : ℝ) := by
        funext z
        simp only [secondChaosTerm, hi, zero_mul]
      rw [he]
      exact varSup_approx_const μ F 0
    · exact varSup_approx_combine (hc i hi) (varSup_approx_const μ F 0)
        (fun p : ℝ × ℝ => res.lam i * (p.1 ^ 2 - 1)) (by fun_prop)
  have hpartial (s : Finset res.ι) : VarSupApprox μ F (partialSecondChaos res W s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : partialSecondChaos res W ∅ = fun _ => (0 : ℝ) := by
        funext z
        exact Finset.sum_empty
      rw [he]
      exact varSup_approx_const μ F 0
    | insert i s hi hprev =>
      rw [partialSecondChaos_insert res W i s hi]
      exact varSup_approx_combine (hterm i) hprev (fun p : ℝ × ℝ => p.1 + p.2) (by fun_prop)
  let U (n : ℕ) := partialSecondChaos res W (thresholdFinset res n)
  let Y := secondChaos res W μ
  have hY : IsSecondChaosLimit res W μ Y := isSecondChaosLimit_secondChaos_of_isonormal res hW
  have hnorm : Tendsto (fun n => eLpNorm (Y - U n) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_partial_threshold res hY.2
  have hnorm' : Tendsto (fun n => eLpNorm (U n - Y) 2 μ) atTop (𝓝 0) := by
    simpa only [eLpNorm_sub_comm Y] using hnorm
  have hprob : TendstoInMeasure μ U atTop Y :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hnorm'
  obtain ⟨φ, _, hφ⟩ := hprob.exists_seq_tendsto_ae
  exact varSup_approx_limit hf (fun n => hpartial (thresholdFinset res (φ n))) hφ

end RieszChaos.ProofsB
