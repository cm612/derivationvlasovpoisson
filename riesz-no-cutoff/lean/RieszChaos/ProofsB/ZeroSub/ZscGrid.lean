module

public import RieszChaos.ProofsB.ZeroSub.ZsbRemove
public import RieszChaos.ProofsB.VarSup.ProcessCLT

/-! # Finite coordinates on the mixture products -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace RieszChaos.ProofsB

theorem zsc_grid_clt {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) {d : ℕ}
    (a : Fin d → Lp ℝ 2 (vlasovMeasure f 0))
    (ha : letI := hf.isProbabilityMeasure_vlasovMeasure_zero
      ∀ i, integralCLM₂ (vlasovMeasure f 0) (a i) = 0) :
    letI := W.mΩ
    letI := W.prob
    letI : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
      fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
    TendstoInDistribution (fun (n : ℕ) (z : Config n) i => varSupProcSum (a i) z)
      atTop (fun ω i => W.W (a i) ω) (fun n => initialProductLaw (F n 0) n) W.μ := by
  letI := W.mΩ
  letI := W.prob
  letI := hf.isProbabilityMeasure_vlasovMeasure_zero
  letI : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun n => isProbabilityMeasure_initialProductLaw hf.isProbabilityMeasure_vlasovMeasure_zero
  have ht : Tendsto (fun n => tvDistPaper (initialProductLaw (F n 0) n)
      (initialProductLaw (f 0) n)) atTop (𝓝 0) := by
    exact (zsb_initial_tv H).congr fun n => tvDistPaper_comm _ _
  refine zsb_distribution_transfer ht (fun n => measurable_pi_iff.mpr fun i => ?_) ?_
  · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (Lp.stronglyMeasurable (a i)).measurable.comp (measurable_pi_apply j))
  · exact varSup_process_clt W.isonormal a ha

#print axioms zsc_grid_clt

end RieszChaos.ProofsB
