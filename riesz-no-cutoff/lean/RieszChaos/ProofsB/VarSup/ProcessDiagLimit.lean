module

public import RieszChaos.ProofsB.VarSup.ProcessLLN
public import RieszChaos.ProofsB.VarSup.ProcessKernel

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- The diagonal difference between the spectral polynomial and its
off-diagonal statistic vanishes in probability under the initial laws. -/
theorem varSup_process_diag_limit {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (t : processTimeInterval T) (k : ℕ)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∀ᶠ n in atTop, initialProductLaw (f 0) n
      {z | ε < |varSupProcPolynomial P t k (fun x => varSupProcSum x z) -
        (pairKernelAverage (varSupProcKernel P t k) z + RieszChaos.m (A_t P.D.Ufam t))|} ≤ δ := by
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨hm, hi, hz⟩ := varSup_process_diag_mean P t k
  have hl := varSup_process_lln hm hi hz he
  filter_upwards [eventually_ge_atTop (1 : ℕ), hl.eventually (gt_mem_nhds hd)] with n hn hb
  have heq (z : Config n) :
      varSupProcPolynomial P t k (fun x => varSupProcSum x z) -
          (pairKernelAverage (varSupProcKernel P t k) z + RieszChaos.m (A_t P.D.Ufam t)) =
        (n : ℝ)⁻¹ * ∑ i, varSupProcDiag P t k (z i) := by
    rw [varSup_process_diag_identity P t k hn, add_sub_cancel_left]
  simp only [heq]
  exact hb.le

end RieszChaos.ProofsB
