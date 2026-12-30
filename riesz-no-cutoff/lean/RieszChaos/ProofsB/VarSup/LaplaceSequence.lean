module

public import RieszChaos.Infra.SecondChaos
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- A single sequence of spectral partial sums approximates the spectral
normalization and every bounded truncation of the Gaussian likelihood. -/
theorem varSup_laplace_sequence
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} (hW : IsonormalProcess μ W)
    {A : H →L[ℝ] H} (res : HasSpectralResolution A) :
    ∃ F : ℕ → Finset res.ι,
      Tendsto (fun n => (1 / 2 : ℝ) * ∑ i ∈ F n, (res.lam i - Real.log (1 + res.lam i)))
        atTop (𝓝 (m A)) ∧
      ∀ K : ℝ, 0 < K →
        Tendsto (fun n => ∫ z, min (Real.exp (-(1 / 2) *
          partialSecondChaos res W (F n) z - m A)) K ∂μ) atTop
          (𝓝 (∫ z, min (Real.exp (-(1 / 2) * secondChaos res W μ z - m A)) K ∂μ)) := by
  classical
  let L (F : Finset res.ι) : ℝ :=
    (1 / 2 : ℝ) * ∑ i ∈ F, (res.lam i - Real.log (1 + res.lam i))
  let I := secondChaos res W μ
  let P := partialSecondChaos res W
  let r (F : Finset res.ι) : ℝ≥0∞ := eLpNorm (I - P F) 2 μ
  have hL : Tendsto L atTop (𝓝 (m A)) := by
    rw [m_eq_spectralLogMass res]
    exact res.summable_logTerm.hasSum.const_mul (1 / 2 : ℝ)
  have hChaos : IsSecondChaosLimit res W μ I := isSecondChaosLimit_secondChaos_of_isonormal res hW
  have hr : Tendsto r atTop (𝓝 0) := hChaos.2
  let J (F : Finset res.ι) : ℝ × ℝ≥0∞ := (L F, r F)
  have hJ : Tendsto J atTop (𝓝 (m A, 0)) := hL.prodMk_nhds hr
  have hcl : (m A, (0 : ℝ≥0∞)) ∈ closure (range J) :=
    mem_closure_of_tendsto hJ (Eventually.of_forall mem_range_self)
  obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose F hF using hx
  have hseq : Tendsto (fun n => J (F n)) atTop (𝓝 (m A, 0)) := by
    simpa only [hF] using hxlim
  have hLseq : Tendsto (fun n => L (F n)) atTop (𝓝 (m A)) := hseq.fst_nhds
  have hrseq : Tendsto (fun n => r (F n)) atTop (𝓝 0) := hseq.snd_nhds
  refine ⟨F, hLseq, ?_⟩
  have hnorm : Tendsto (fun n => eLpNorm (P (F n) - I) 2 μ) atTop (𝓝 0) := by
    simpa only [r, eLpNorm_sub_comm (I : Ω → ℝ)] using hrseq
  have hprob : TendstoInMeasure μ (fun n => P (F n)) atTop I :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hnorm
  have hPmeas (n : ℕ) : AEMeasurable (P (F n)) μ :=
    (memLp_partialSecondChaos_of_isonormal res hW (F n)).aestronglyMeasurable.aemeasurable
  have hweak := hprob.tendstoInDistribution hPmeas
  intro K hK
  let g (x : ℝ) := min (Real.exp (-(1 / 2) * x - m A)) K
  have hg : Continuous g :=
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).min continuous_const
  have hb (x : ℝ) : ‖g x‖ ≤ K := by
    rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le hK.le)]
    exact min_le_right _ _
  let G : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg K hb
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hPmeas hChaos.1.aestronglyMeasurable.aemeasurable).mp hweak G

end RieszChaos.ProofsB
